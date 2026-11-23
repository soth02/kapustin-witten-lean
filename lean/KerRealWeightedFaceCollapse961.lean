import KerRealCubicalFaceScaling958
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace KerRealWeightedFaceCollapse961
abbrev Face := Fin 2 → ℝ
abbrev Z := Fin 3 → ℝ
noncomputable def weight (w : Face) : ℝ :=
  1 / (Real.sqrt (1 + (w 0)^2 + (w 1)^2))^3
noncomputable def facePoint (j : Fin 3) (positive : Bool) (eps : ℝ) (w : Face) : Z :=
  Fin.insertNth j (if positive then eps else -eps) (eps • w)

/-- The weight is strictly positive: its square-root argument is at least `1`. -/
theorem weight_pos (w : Face) : 0 < weight w := by
  unfold weight
  positivity

/-- The weight is continuous on all of `Face`. -/
theorem weight_continuous : Continuous weight := by
  have hin : Continuous (fun w : Face => 1 + (w 0)^2 + (w 1)^2) :=
    (continuous_const.add ((continuous_apply 0).pow 2)).add ((continuous_apply 1).pow 2)
  exact continuous_const.div (hin.sqrt.pow 3)
    (fun w => (pow_pos (Real.sqrt_pos.2 (by positivity)) 3).ne')

/-- The fixed square `faceCube 1 = [-1, 1]^2` is compact. -/
theorem faceCube_one_compact : IsCompact (KerRealCubicalFaceScaling958.faceCube 1) :=
  isCompact_Icc

/-- The weight is integrable on the fixed square. -/
theorem weight_integrableOn :
    IntegrableOn weight (KerRealCubicalFaceScaling958.faceCube 1) (volume : Measure Face) :=
  weight_continuous.continuousOn.integrableOn_compact faceCube_one_compact

/-- The unevaluated mass is strictly positive (positive weight, positive square volume). -/
theorem weight_mass_pos :
    0 < ∫ w in KerRealCubicalFaceScaling958.faceCube 1, weight w ∂(volume : Measure Face) := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun w => (weight_pos w).le)
    weight_integrableOn]
  have hsupp : Function.support weight = univ :=
    eq_univ_of_forall fun w => (weight_pos w).ne'
  rw [hsupp, univ_inter, KerRealCubicalFaceScaling958.faceCube, Real.volume_Icc_pi]
  simp only [Fin.prod_univ_two]
  have h2 : (0 : ENNReal) < ENNReal.ofReal (1 - -1) := ENNReal.ofReal_pos.2 (by norm_num)
  exact ENNReal.mul_pos h2.ne' h2.ne'

/-- For fixed `eps`, the face point depends continuously on the tangential variable. -/
theorem facePoint_continuous_w (j : Fin 3) (positive : Bool) (eps : ℝ) :
    Continuous (fun w : Face => facePoint j positive eps w) := by
  unfold facePoint
  exact Continuous.finInsertNth j continuous_const (continuous_id.const_smul eps)

/-- For fixed `w`, the face point depends continuously on `eps`. -/
theorem facePoint_continuous_eps (j : Fin 3) (positive : Bool) (w : Face) :
    Continuous (fun eps : ℝ => facePoint j positive eps w) := by
  unfold facePoint
  exact Continuous.finInsertNth j
    (continuous_if_const _ (fun _ => continuous_id) (fun _ => continuous_neg))
    (continuous_id.smul continuous_const)

/-- At `eps = 0` every face point is the origin, for either sign. -/
theorem facePoint_zero (j : Fin 3) (positive : Bool) (w : Face) :
    facePoint j positive 0 w = 0 := by
  funext k
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k', rfl⟩ <;> simp [facePoint]

theorem weighted_face_collapse
    (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (j : Fin 3) (positive : Bool) :
    IntegrableOn weight (KerRealCubicalFaceScaling958.faceCube 1) (volume : Measure Face) ∧
    (∀ eps : ℝ, 0 < eps → IntegrableOn
      (fun w => weight w * phi (facePoint j positive eps w))
      (KerRealCubicalFaceScaling958.faceCube 1) (volume : Measure Face)) ∧
    Tendsto (fun eps : ℝ => ∫ w in KerRealCubicalFaceScaling958.faceCube 1,
      weight w * phi (facePoint j positive eps w) ∂(volume : Measure Face))
      (nhdsWithin 0 (Ioi 0))
      (nhds ((∫ w in KerRealCubicalFaceScaling958.faceCube 1,
        weight w ∂(volume : Measure Face)) * phi (0 : Z))) := by
  -- a global bound on `phi` from continuity and compact support
  obtain ⟨C, hC⟩ := hphi.continuous.bounded_above_of_compact_support hc
  have hF : ∀ eps : ℝ, Continuous (fun w : Face => weight w * phi (facePoint j positive eps w)) :=
    fun eps => weight_continuous.mul (hphi.continuous.comp (facePoint_continuous_w j positive eps))
  refine ⟨weight_integrableOn,
    fun eps _ => (hF eps).continuousOn.integrableOn_compact faceCube_one_compact, ?_⟩
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure Face).restrict (KerRealCubicalFaceScaling958.faceCube 1))
    (l := nhdsWithin (0 : ℝ) (Ioi 0))
    (F := fun eps w => weight w * phi (facePoint j positive eps w))
    (f := fun w => weight w * phi 0)
    (fun w => weight w * C)
    (Eventually.of_forall fun eps => (hF eps).aestronglyMeasurable)
    (Eventually.of_forall fun eps => ae_of_all _ fun w => by
      show ‖weight w * phi (facePoint j positive eps w)‖ ≤ weight w * C
      rw [norm_mul, Real.norm_of_nonneg (weight_pos w).le]
      exact mul_le_mul_of_nonneg_left (hC _) (weight_pos w).le)
    (weight_integrableOn.mul_const C)
    (ae_of_all _ fun w => by
      have h0 : Tendsto (fun eps : ℝ => facePoint j positive eps w)
          (nhdsWithin 0 (Ioi 0)) (𝓝 (0 : Z)) := by
        have h := (facePoint_continuous_eps j positive w).tendsto 0
        rw [facePoint_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      exact ((hphi.continuous.tendsto 0).comp h0).const_mul (weight w))
  simpa only [integral_mul_const] using hlim
end KerRealWeightedFaceCollapse961

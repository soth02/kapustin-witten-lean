/-
compact-leaf-o-repair-lean-117: discharge of the integrability hypothesis of `leafO1_of_divergence`:
`H0Density v` is integrable on `spatialMeasure` for SliceCore `v`, from the pointwise bound
`H0Density ≤ 16 · spatialDensity` (Clifford diagonal + |M₀u|² ≤ 4|u|²) and the accepted
`KWPhysConeEnergy.spatialDensity_integrable` (reachable at the 036 prefix).
-/
import LeafOAssembly
import CPhysConeEnergy

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
namespace KWLeafO117

open MeasureTheory Set Filter
open KWA3StaticSlices KWA3SliceCore KWStaticKWAlgebra KWAngularOperator KWAngularCarrier KWValueCarrier KWCSliceJets
open KWA3SliceEnergy KWA3SliceMeasure KWLeafO112 KWLeafO112Review
open scoped ContDiff

theorem Mt_bound (x : Fin 24 → ℝ) : dot (MtV x) (MtV x) ≤ 4 * dot x x := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [MtV]
  linarith [sq_nonneg (x 10 + x 14), sq_nonneg (x 9 - x 17), sq_nonneg (x 12 - x 16), sq_nonneg (x 11 - x 13), sq_nonneg (x 12 - x 20), sq_nonneg (x 9 + x 19), sq_nonneg (x 4 - x 8), sq_nonneg (x 3 + x 23), sq_nonneg (x 6 - x 22), sq_nonneg (x 16 - x 20), sq_nonneg (x 11 + x 15), sq_nonneg (x 10 - x 18), sq_nonneg (x 1 - x 23), sq_nonneg (x 0 - x 8), sq_nonneg (x 7 + x 21), sq_nonneg (x 2 + x 22), sq_nonneg (x 5 - x 21), sq_nonneg (x 0 - x 4), sq_nonneg (x 5 + x 7), sq_nonneg (x 2 + x 6), sq_nonneg (x 1 + x 3), sq_nonneg (x 17 + x 19), sq_nonneg (x 14 + x 18), sq_nonneg (x 13 + x 15)]

theorem H0Vec_bound (u dx dw dy : Fin 24 → ℝ) (s : ℝ) :
    dot (H0Vec u dx dw dy s) (H0Vec u dx dw dy s)
      ≤ 4 * (dot dx dx + dot dw dw + dot dy dy + s ^ 2 * (4 * dot u u)) := by
  have h1 : dot (H0Vec u dx dw dy s) (H0Vec u dx dw dy s)
      ≤ 4 * (dot (PxV dx) (PxV dx) + dot (PwV dw) (PwV dw) + dot (PyV dy) (PyV dy)
        + s ^ 2 * dot (MtV u) (MtV u)) := by
    unfold H0Vec
    simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (PxV dx i - PwV dw i), sq_nonneg (PxV dx i - PyV dy i),
      sq_nonneg (PxV dx i - s * MtV u i), sq_nonneg (PwV dw i - PyV dy i),
      sq_nonneg (PwV dw i - s * MtV u i), sq_nonneg (PyV dy i - s * MtV u i)]
  rw [cliff_xx, cliff_ww, cliff_yy] at h1
  have h2 := mul_le_mul_of_nonneg_left (Mt_bound u) (sq_nonneg s)
  linarith

theorem H0Density_nonneg (v : SliceCorrection) (z : SpatialPoint) : 0 ≤ H0Density v z := by
  unfold H0Density; positivity

theorem H0Density_le (v : SliceCorrection) (z : SpatialPoint) : H0Density v z ≤ 16 * spatialDensity v z := by
  have h := H0Vec_bound (flatV (valueAt v z)) (flatV (derivAt v z 0)) (flatV (derivAt v z 1))
    (flatV (derivAt v z 2)) (1 / z 2)
  unfold H0Vec at h
  rw [H0Density_flat, H0Flat_eq, spatialDensity_flat]
  have a := dot_self_nonneg (flatV (derivAt v z 0))
  have b := dot_self_nonneg (flatV (derivAt v z 1))
  have c := dot_self_nonneg (flatV (derivAt v z 2))
  have d := mul_nonneg (sq_nonneg (1 / z 2)) (dot_self_nonneg (flatV (valueAt v z)))
  nlinarith

theorem coef_smooth (v : SliceCorrection) (hv : SliceCore v) (s : Fin 2 × Fin 4 × Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => sliceCoefficient v q s) := by
  obtain ⟨f, c, k⟩ := s
  unfold sliceCoefficient
  by_cases hf : f = 0
  · simp only [hf, if_true]
    exact (contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ (Fin 3 → ℝ) c).comp (contDiff_fst.comp hv.1))
  · simp only [hf, if_false]
    exact (contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ (Fin 3 → ℝ) c).comp (contDiff_snd.comp hv.1))

theorem PxV_cont : Continuous PxV := continuous_pi fun i => by fin_cases i <;> simp [PxV] <;> fun_prop
theorem PwV_cont : Continuous PwV := continuous_pi fun i => by fin_cases i <;> simp [PwV] <;> fun_prop
theorem PyV_cont : Continuous PyV := continuous_pi fun i => by fin_cases i <;> simp [PyV] <;> fun_prop
theorem MtV_cont : Continuous MtV := continuous_pi fun i => by fin_cases i <;> simp [MtV] <;> fun_prop

theorem flat_deriv_cont (v : SliceCorrection) (hv : SliceCore v) (j : Fin 3) :
    Continuous (fun z => flatV (derivAt v z j)) :=
  continuous_pi fun n => by
    simp only [flatV, derivAt_apply]; exact sD_continuous _ (coef_smooth v hv _) j

theorem flat_value_cont (v : SliceCorrection) (hv : SliceCore v) :
    Continuous (fun z => flatV (valueAt v z)) :=
  continuous_pi fun n => by
    simp only [flatV, valueAt_apply]; exact (coef_smooth v hv _).continuous

theorem H0Density_continuousOn (v : SliceCorrection) (hv : SliceCore v) :
    ContinuousOn (H0Density v) spatialH := by
  have hs : ContinuousOn (fun z : SpatialPoint => 1 / z 2) spatialH :=
    continuousOn_const.div (continuous_apply 2).continuousOn (fun z hz => ne_of_gt hz)
  have hc : ∀ n : Fin 24, ContinuousOn (fun z => PxV (flatV (derivAt v z 0)) n + PwV (flatV (derivAt v z 1)) n
      + PyV (flatV (derivAt v z 2)) n + (1 / z 2) * MtV (flatV (valueAt v z)) n) spatialH := fun n =>
    (((((continuous_apply n).comp (PxV_cont.comp (flat_deriv_cont v hv 0))).add
      ((continuous_apply n).comp (PwV_cont.comp (flat_deriv_cont v hv 1)))).add
      ((continuous_apply n).comp (PyV_cont.comp (flat_deriv_cont v hv 2)))).continuousOn).add
      (hs.mul ((continuous_apply n).comp (MtV_cont.comp (flat_value_cont v hv))).continuousOn)
  have he : H0Density v = fun z => dot (H0Flat v z) (H0Flat v z) := funext (H0Density_flat v)
  rw [he]
  simp only [H0Flat_eq, dot]
  exact continuousOn_finset_sum _ (fun n _ => (hc n).mul (hc n))

/-- The integrability residual of `leafO1_of_divergence`, discharged. -/
theorem H0Density_integrable (v : SliceCorrection) (hv : SliceCore v) :
    Integrable (H0Density v) spatialMeasure := by
  have hm : AEStronglyMeasurable (H0Density v) spatialMeasure := by
    unfold spatialMeasure
    exact (H0Density_continuousOn v hv).aestronglyMeasurable measurableSet_spatialH
  refine Integrable.mono' ((KWPhysConeEnergy.spatialDensity_integrable hv).const_mul 16) hm
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (H0Density_nonneg v z)]
  exact H0Density_le v z

/-- (O1) conditional on the single remaining named hypothesis: the actual divergence identity. -/
theorem leafO1_of_divergence' (hdiv : ∀ v : SliceCorrection, SliceCore v → ∃ W : Fin 3 → SpatialPoint → ℝ,
      (∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (W j) ∧ HasCompactSupport (W j) ∧ tsupport (W j) ⊆ spatialH) ∧
      ∀ z ∈ spatialH, ∑ j, spatialCoordDeriv (W j) z j =
        5 * divG (flatV (valueAt v z)) (flatV (derivAt v z 0)) (flatV (derivAt v z 1)) (flatV (derivAt v z 2))
            0 0 0 (1 / z 2)
          + 2 * divH (flatV (valueAt v z)) (flatV (derivAt v z 2)) (1 / z 2)) :
    LeafO1Statement :=
  leafO1_of_divergence hdiv H0Density_integrable

end KWLeafO117

#print axioms KWLeafO117.Mt_bound
#print axioms KWLeafO117.H0Density_le
#print axioms KWLeafO117.H0Density_integrable
#print axioms KWLeafO117.leafO1_of_divergence'
set_option pp.all true in
#check @KWLeafO117.leafO1_of_divergence'

import KerRealCubicalFaceScaling958
import KerRealFixedCutoffs934
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ContDiff Topology
noncomputable section
namespace KerRealDerivativeFaceVanish962
abbrev Face := Fin 2 → ℝ
abbrev Z := KerRealE1SymbolBridge924.Z
noncomputable def rho (w : Face) : ℝ := Real.sqrt (1 + (w 0)^2 + (w 1)^2)
noncomputable def sign (positive : Bool) : ℝ := if positive then 1 else -1
noncomputable def facePoint (j : Fin 3) (positive : Bool) (eps : ℝ) (w : Face) : Z :=
  Fin.insertNth j (sign positive * eps) (eps • w)

/-- The face weight is at least one. -/
theorem one_le_rho (w : Face) : 1 ≤ rho w :=
  Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)])

theorem rho_continuous : Continuous rho :=
  Real.continuous_sqrt.comp
    ((continuous_const.add ((continuous_apply 0).pow 2)).add ((continuous_apply 1).pow 2))

/-- The face point is jointly continuous in `(eps, w)`. -/
theorem facePoint_continuous (j : Fin 3) (positive : Bool) :
    Continuous (fun p : ℝ × Face => facePoint j positive p.1 p.2) :=
  Continuous.finInsertNth j (continuous_const.mul continuous_fst)
    (continuous_fst.smul continuous_snd)

/-- The face integrand is continuous on all of `Face`, for every `eps`. -/
theorem integrand_continuous (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (j : Fin 3) (positive : Bool) (eps : ℝ) :
    Continuous (fun w : Face => KerRealE1SymbolBridge924.coordDeriv phi
      (facePoint j positive eps w) j / rho w) := by
  have hD : Continuous (fun q : Z => KerRealE1SymbolBridge924.coordDeriv phi q j) :=
    (KerRealNewtonianTestIntegrability944.contDiff_coordDeriv hphi j).continuous
  have hQ : Continuous (fun w : Face => facePoint j positive eps w) :=
    (facePoint_continuous j positive).comp (Continuous.prodMk continuous_const continuous_id)
  exact (hD.comp hQ).div rho_continuous (fun w => (lt_of_lt_of_le one_pos (one_le_rho w)).ne')

/-- One derivative bound, chosen on a fixed compact set before `eps` and `w`. -/
theorem derivative_bound (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (j : Fin 3) (positive : Bool) :
    ∃ A : ℝ, ∀ eps : ℝ, 0 ≤ eps → eps ≤ 1 →
      ∀ w ∈ KerRealCubicalFaceScaling958.faceCube 1,
        ‖KerRealE1SymbolBridge924.coordDeriv phi (facePoint j positive eps w) j / rho w‖ ≤ A := by
  have hD : Continuous (fun q : Z => KerRealE1SymbolBridge924.coordDeriv phi q j) :=
    (KerRealNewtonianTestIntegrability944.contDiff_coordDeriv hphi j).continuous
  have hS : IsCompact (KerRealCubicalFaceScaling958.faceCube 1) := by
    unfold KerRealCubicalFaceScaling958.faceCube
    exact isCompact_Icc
  have hK : IsCompact ((fun p : ℝ × Face => facePoint j positive p.1 p.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ KerRealCubicalFaceScaling958.faceCube 1)) :=
    (isCompact_Icc.prod hS).image (facePoint_continuous j positive)
  obtain ⟨A, hA⟩ := IsCompact.exists_bound_of_continuousOn hK hD.continuousOn
  refine ⟨A, fun eps h0 h1 w hw => ?_⟩
  have hmem : facePoint j positive eps w ∈ (fun p : ℝ × Face => facePoint j positive p.1 p.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ KerRealCubicalFaceScaling958.faceCube 1) :=
    Set.mem_image_of_mem _ (Set.mk_mem_prod (show eps ∈ Set.Icc (0 : ℝ) 1 from ⟨h0, h1⟩) hw)
  have hrho : 0 < rho w := lt_of_lt_of_le one_pos (one_le_rho w)
  rw [norm_div, Real.norm_of_nonneg hrho.le]
  exact (div_le_self (norm_nonneg _) (one_le_rho w)).trans (hA _ hmem)

theorem derivative_face_vanish
    (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (j : Fin 3) (positive : Bool) :
    (∀ eps : ℝ, 0 < eps → IntegrableOn
      (fun w : Face => KerRealE1SymbolBridge924.coordDeriv phi
        (facePoint j positive eps w) j / rho w)
      (KerRealCubicalFaceScaling958.faceCube 1) (volume : Measure Face)) ∧
    Tendsto (fun eps : ℝ => eps *
      ∫ w in KerRealCubicalFaceScaling958.faceCube 1,
        KerRealE1SymbolBridge924.coordDeriv phi (facePoint j positive eps w) j /
          rho w ∂(volume : Measure Face))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  refine ⟨fun eps _ => ?_, ?_⟩
  · unfold KerRealCubicalFaceScaling958.faceCube
    exact (integrand_continuous phi hphi j positive eps).integrableOn_Icc
  · obtain ⟨A, hA⟩ := derivative_bound phi hphi j positive
    have hSfin : (volume : Measure Face) (KerRealCubicalFaceScaling958.faceCube 1) < ⊤ := by
      unfold KerRealCubicalFaceScaling958.faceCube
      exact isCompact_Icc.measure_lt_top
    set C : ℝ := A * (volume : Measure Face).real (KerRealCubicalFaceScaling958.faceCube 1)
      with hC
    have hmaj : Tendsto (fun eps : ℝ => eps * C) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      ((continuous_mul_right C).tendsto' 0 0 (zero_mul C)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with eps heps
    rw [norm_mul, Real.norm_of_nonneg heps.1.le]
    exact mul_le_mul_of_nonneg_left
      (norm_setIntegral_le_of_norm_le_const hSfin (hA eps heps.1.le heps.2.le)) heps.1.le

end KerRealDerivativeFaceVanish962

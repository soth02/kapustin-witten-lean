import Hpt156

set_option autoImplicit false
noncomputable section
namespace KWGlueHpt156
open scoped ContDiff
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure MeasureTheory
open KWEnergyStepC3S5Lean240 KWEnergyStepC3Glue333
open KWEnergyStepC3Glue326 (Adm Clause2 phi_smooth abs_phi_le_one)
open KWEnergyStepC3S12Seam287 (phi P_knot P_int P_end seamR seamR_nonneg)
open KWEnergyStepC3S11Lean245 (P_ordStar)
open KWE3RestrictK147Rev (KsetE restrictKE)
open KWE3JetCarrier121 (coreElement)

theorem cutoff_norm_le (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R)
    {φ : SpatialPoint → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hb : ∀ z ∈ spatialH, |φ z| ≤ 1) (hs : tsupport (spatialGrad φ) ⊆ KsetE R)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z ∈ KsetE R, gradSq φ z ≤ C)
    {v : SliceCorrection} (hv : SliceCore v) (hm : MemLp (KWE3HExt146.Hpt d v) 2 spatialMeasure)
    (hw : MemLp (KWE3HExt146.Hpt d (cutoffMul φ v)) 2 spatialMeasure) :
    ‖hw.toLp _‖ ≤ ‖hm.toLp _‖ + Real.sqrt C * ‖restrictKE R hR (coreElement v hv)‖ := by
  have key : ‖hw.toLp _‖ ≤
      ‖hm.norm.toLp _ + Real.sqrt C • (memLp_slot_indicator R hR hv).toLp _‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hw.coeFn_toLp,
      Lp.coeFn_add (hm.norm.toLp _) (Real.sqrt C • (memLp_slot_indicator R hR hv).toLp _),
      Lp.coeFn_smul (Real.sqrt C) ((memLp_slot_indicator R hR hv).toLp _),
      hm.norm.coeFn_toLp, (memLp_slot_indicator R hR hv).coeFn_toLp,
      ae_mem_spatialH] with z h1 h2 h3 h4 h5 hz
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul,
      Real.norm_of_nonneg (by positivity), s5Body d φ hφ v hv z]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hb z hz))
      (sigma_le R hs hC0 hC v z)
  refine key.trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_toLp_slot R hR hv]
  have hn : ‖hm.norm.toLp _‖ = ‖hm.toLp _‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm]
  rw [hn]

/-- The single constant is selected from the partition before any field is bound. -/
theorem clause2ResAll (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) :
    Clause2ResAll d R hR := by
  intro N χinf χ hA
  obtain ⟨C, hC0, hC⟩ := exists_pieceBounds R hA
  refine ⟨∑ i, Real.sqrt (C i), Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _), ?_⟩
  intro v hv hm
  have hmw := fun i => cutoff_memLp d R hR (phi_smooth hA.1 hA.2.1 i)
    (abs_phi_le_one hA.2.2.1 i) (phi_support hA i) (hC0 i) (hC i) hv hm
  refine ⟨hmw, fun i => ?_⟩
  refine (cutoff_norm_le d R hR (phi_smooth hA.1 hA.2.1 i)
    (abs_phi_le_one hA.2.2.1 i) (phi_support hA i) (hC0 i) (hC i) hv hm (hmw i)).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (C j)) (Finset.mem_univ i))
    (norm_nonneg _)) _

theorem glueAll (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) :
    KWEnergyStepC3S12Cover308.GlueAll d R hR :=
  glueAll_of_clause2ResAll d R hR (clause2ResAll d R hR)

theorem seamG (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (R0 : ℝ) (hK : P_knot d)
    (hO : P_ordStar d (seamR d R0) (seamR_nonneg d hd R0))
    (hI : P_int d (seamR d R0) (seamR_nonneg d hd R0)) (hE : P_end d R0) :
    ∃ R : ℝ, ∃ hR : 0 ≤ R, KWEnergyCoreTLean228.StepC3 d R hR :=
  seamG_clause2 d hd hs R0 hK hO hI hE (clause2ResAll d _ _)
end KWGlueHpt156

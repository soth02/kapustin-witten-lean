import Glue326

/-!
# Job energy-stepc3-glue-clause12-repair-lean-333, module 1: the pointwise jet Leibniz rule and its compact bound

`sliceEnergyJet (cutoffMul φ v) z = φ z • sliceEnergyJet v z + gradTerm φ v z` (CSliceJets:29 jet, 240
`spatialCoordDeriv_mul`), `‖gradTerm φ v z‖² = gradSq φ z * ‖slotVec v z‖²`, `gradSq φ` bounded on the compact
`KsetE R` (147) and zero off it when `tsupport (spatialGrad φ) ⊆ KsetE R` (the `Adm` support clause).  The
pointwise bound `jet_cutoff_pointwise_le` uses `|φ z|` explicitly; `|φ| ≤ 1` enters only in module 2.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3Glue333

open scoped ContDiff
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports
open KWEnergyStepC3S5Lean240 (cutoffMul spatialGrad spatialCoordDeriv_mul)
open KWE3RestrictK147Rev (KsetE KsetE_sub_Kset KsetE_measurable)

abbrev SP := SpatialPoint

theorem sliceCoefficient_cutoffMul (φ : SP → ℝ) (v : SliceCorrection) (z : SP) (i : Slot) :
    sliceCoefficient (cutoffMul φ v) z i = φ z * sliceCoefficient v z i := by
  simp only [sliceCoefficient, cutoffMul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

/-- The commutator term of the jet Leibniz rule: zero Hardy slots, `∂ₐφ · vᵢ` in the derivative slots. -/
def gradTerm (φ : SP → ℝ) (v : SliceCorrection) (z : SP) : SliceJetValue :=
  (WithLp.equiv 2 _).symm (fun i : Fin 4 × Slot =>
    if h : i.1.val = 0 then 0
    else spatialCoordDeriv φ z ⟨i.1.val - 1, by omega⟩ * sliceCoefficient v z i.2)

/-- **Jet Leibniz rule** for a smooth cutoff. -/
theorem sliceEnergyJet_cutoffMul {φ : SP → ℝ} (hφ : ContDiff ℝ ∞ φ) {v : SliceCorrection}
    (hv : SliceCore v) (z : SP) :
    sliceEnergyJet (cutoffMul φ v) z = φ z • sliceEnergyJet v z + gradTerm φ v z := by
  refine PiLp.ext (fun j => ?_)
  obtain ⟨d, i⟩ := j
  have hcf : (fun q => sliceCoefficient (cutoffMul φ v) q i) = fun q => φ q * sliceCoefficient v q i :=
    funext (fun q => sliceCoefficient_cutoffMul φ v q i)
  by_cases hd : d.val = 0
  · have hd' : d = 0 := Fin.ext hd
    simp [sliceEnergyJet, gradTerm, hd', sliceCoefficient_cutoffMul, mul_div_assoc]
  · simp only [sliceEnergyJet, gradTerm, hd, PiLp.add_apply, PiLp.smul_apply, WithLp.equiv_symm_pi_apply,
      dif_neg, not_false_eq_true, smul_eq_mul]
    rw [hcf]
    exact spatialCoordDeriv_mul φ _ hφ (sliceCoefficient_core v hv i).1 z _

/-- Euclidean gradient square of `φ` at `z`. -/
def gradSq (φ : SP → ℝ) (z : SP) : ℝ := ∑ a : Fin 3, spatialCoordDeriv φ z a ^ 2

/-- Slot vector of `v` at `z` (the `restrictKE` reading, RevEuclid147 `restrictKE_spec`). -/
def slotVec (v : SliceCorrection) (z : SP) : EuclideanSpace ℝ Slot :=
  (WithLp.equiv 2 (Slot → ℝ)).symm (fun i => sliceCoefficient v z i)

theorem gradTerm_norm_sq (φ : SP → ℝ) (v : SliceCorrection) (z : SP) :
    ‖gradTerm φ v z‖ ^ 2 = gradSq φ z * ‖slotVec v z‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [gradTerm, slotVec, gradSq, WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ, Finset.sum_mul_sum]
  simp [mul_pow]

theorem KsetE_isCompact (R : ℝ) : IsCompact (KsetE R) :=
  (isCompact_closedBall (0 : SP) (2 * R + 1)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) (KsetE_sub_Kset R)

theorem gradSq_continuous {φ : SP → ℝ} (hφ : ContDiff ℝ ∞ φ) : Continuous (gradSq φ) := by
  unfold gradSq
  apply continuous_finset_sum
  intro a _
  have h : (fun z => spatialCoordDeriv φ z a ^ 2) =
      fun z => (fderiv ℝ φ z (spatialCoordinateVector a)) ^ 2 := by
    funext z
    exact congrArg (· ^ 2) (congrFun (spatial_coord_eq_fderiv φ hφ a) z)
  rw [h]
  exact ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2

/-- The gradient constant of a cutoff on the compact `KsetE R`, chosen before any field enters scope. -/
theorem exists_gradSq_bound {φ : SP → ℝ} (hφ : ContDiff ℝ ∞ φ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ KsetE R, gradSq φ z ≤ C := by
  obtain ⟨C, hC⟩ := (KsetE_isCompact R).exists_bound_of_continuousOn (gradSq_continuous hφ).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  have := hC z hz
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

theorem gradSq_eq_zero_of_nmem {φ : SP → ℝ} (R : ℝ) (hs : tsupport (spatialGrad φ) ⊆ KsetE R)
    {z : SP} (hz : z ∉ KsetE R) : gradSq φ z = 0 := by
  have h0 : spatialGrad φ z = 0 := image_eq_zero_of_nmem_tsupport (fun h => hz (hs h))
  unfold gradSq
  apply Finset.sum_eq_zero
  intro a _
  have := congrFun h0 a.succ
  simp only [spatialGrad, Fin.cases_succ, Pi.zero_apply] at this
  rw [this]; ring

theorem gradTerm_norm_le {φ : SP → ℝ} (R : ℝ) (hs : tsupport (spatialGrad φ) ⊆ KsetE R)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z ∈ KsetE R, gradSq φ z ≤ C) (v : SliceCorrection) (z : SP) :
    ‖gradTerm φ v z‖ ≤ Real.sqrt C * ‖(KsetE R).indicator (slotVec v) z‖ := by
  by_cases hz : z ∈ KsetE R
  · rw [Set.indicator_of_mem hz, ← Real.sqrt_sq (norm_nonneg (gradTerm φ v z)), gradTerm_norm_sq]
    calc Real.sqrt (gradSq φ z * ‖slotVec v z‖ ^ 2)
        ≤ Real.sqrt (C * ‖slotVec v z‖ ^ 2) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hC z hz) (sq_nonneg _))
      _ = Real.sqrt C * Real.sqrt (‖slotVec v z‖ ^ 2) := Real.sqrt_mul hC0 _
      _ = Real.sqrt C * ‖slotVec v z‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
  · have h2 : ‖gradTerm φ v z‖ ^ 2 = 0 := by
      rw [gradTerm_norm_sq, gradSq_eq_zero_of_nmem R hs hz, zero_mul]
    rw [Set.indicator_of_not_mem hz, norm_zero, mul_zero]
    exact le_of_eq ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- **Pointwise Leibniz bound**, with the gradient constant `√C` uniform in `v`. -/
theorem jet_cutoff_pointwise_le {φ : SP → ℝ} (hφ : ContDiff ℝ ∞ φ) (R : ℝ)
    (hs : tsupport (spatialGrad φ) ⊆ KsetE R) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z ∈ KsetE R, gradSq φ z ≤ C)
    {v : SliceCorrection} (hv : SliceCore v) (z : SP) :
    ‖sliceEnergyJet (cutoffMul φ v) z‖ ≤
      |φ z| * ‖sliceEnergyJet v z‖ + Real.sqrt C * ‖(KsetE R).indicator (slotVec v) z‖ := by
  rw [sliceEnergyJet_cutoffMul hφ hv z]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add_left (gradTerm_norm_le R hs hC0 hC v z) _

end KWEnergyStepC3Glue333

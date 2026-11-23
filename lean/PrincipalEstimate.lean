/-
Packet 034, parent lane: the three exact plan outputs, on the actual consumer, with
only `SliceCore v` and `0 < r` as hypotheses.

1. `principal_energy_identity : ET v r = Egrad v r - W v r`
2. `principal_remainder_bound : |W v r| ≤ (1/2) * Egrad v r + (9/2) * E0 v r`
3. `principal_estimate       : (1/2) * Egrad v r ≤ ET v r + (9/2) * E0 v r`
-/
import PrincipalIdentity
import PrincipalBound
import PrincipalAlgebra

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPrincipal034

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034A KWPrincipal034B
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

variable {v : SliceCorrection}

/-- The pointwise off-diagonal remainder of `‖T‖²`. -/
noncomputable def offInt (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) : ℝ :=
  ∑ j : Fin 3, ∑ k : Fin 3, (if j = k then 0 else ⟪d v r u j, L j k (d v r u k)⟫_ℝ)

/-- The actual pointwise expansion of the tangential-term norm (lane A, at the actual fiber). -/
theorem tangential_pointwise (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    ‖tangentialTerm (angularOutput v r u)‖ ^ 2
      = (∑ j : Fin 3, ‖d v r u j‖ ^ 2) - offInt v r u := by
  rw [tangentialTerm_eq, offInt]
  exact tangential_norm_expand (fun j => d v r u j)

theorem integral_offInt (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    (∫ u : sphere (0 : E3) 1, offInt v r u ∂σplus) = W v r := by
  rw [← offdiag_integral_eq_W hv hr]
  simp only [offInt]
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun k _ => by
        by_cases h : j = k
        · simp only [if_pos h]; exact integrable_zero _ _ _
        · simp only [if_neg h]; exact integrable_inner_d_L_d hv r j k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ (fun k _ => by
        by_cases h : j = k
        · simp only [if_pos h]; exact integrable_zero _ _ _
        · simp only [if_neg h]; exact integrable_inner_d_L_d hv r j k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : j = k
  · simp [h]
  · simp only [if_neg h]

/-! ## Target 1 -/

/-- **`principal_energy_identity`.**  Only core and radius hypotheses. -/
theorem principal_energy_identity (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    ET v r = Egrad v r - W v r := by
  have hsplit : ET v r
      = (∫ u : sphere (0 : E3) 1, (∑ j : Fin 3, ‖d v r u j‖ ^ 2) ∂σplus)
        - ∫ u : sphere (0 : E3) 1, offInt v r u ∂σplus := by
    rw [ET, integral_congr_ae (Filter.Eventually.of_forall (tangential_pointwise v r))]
    exact integral_sub (integrable_gradsum hv r)
      (by simpa only [offInt] using integrable_offdiag_sum hv r)
  rw [hsplit, integral_offInt hv hr]
  rfl

/-! ## Target 2 -/

/-- **`principal_remainder_bound`.**  Only core and radius hypotheses. -/
theorem principal_remainder_bound (hv : SliceCore v) (r : ℝ) :
    |W v r| ≤ (1/2 : ℝ) * Egrad v r + (9/2 : ℝ) * E0 v r := by
  refine remainder_bound_of_pointwise hv r fun u => ?_
  simpa only [wInt, youngRHS] using
    pointwise_young (u : E3) (sphere_coord_sq u) (valueOutput v r u) (fun k => d v r u k)

/-! ## Target 3 -/

/-- **`principal_estimate`.**  The principal angular-energy estimate with the written
constants `1/2` and `9/2`.  Only core and radius hypotheses. -/
theorem principal_estimate (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    (1/2 : ℝ) * Egrad v r ≤ ET v r + (9/2 : ℝ) * E0 v r := by
  have hid := principal_energy_identity hv hr
  have hb := (abs_le.mp (principal_remainder_bound hv r)).2
  linarith

end KWPrincipal034

#print axioms KWPrincipal034.principal_energy_identity
#print axioms KWPrincipal034.principal_remainder_bound
#print axioms KWPrincipal034.principal_estimate

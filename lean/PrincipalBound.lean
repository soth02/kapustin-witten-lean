/-
Packet 034, parent lane: the integral-level remainder bound.

`W` is first written as a single integral of the finite pair sum (every term is
separately integrable, proved in `PrincipalSplit`), then dominated pointwise and
integrated with `integral_mono`.  The pointwise Young inequality is taken here as an
explicit hypothesis `hpt` so that this analytic step is independent of the fiber
algebra; `PrincipalEstimate` discharges `hpt` from the accepted Clifford facts.
-/
import PrincipalSplit

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPrincipal034

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

variable {v : SliceCorrection}

/-- The pointwise integrand of `W`. -/
noncomputable def wInt (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) : ℝ :=
  ∑ j : Fin 3, ∑ k : Fin 3,
    (if j = k then 0 else (u : E3) j * ⟪valueOutput v r u, L j k (d v r u k)⟫_ℝ)

theorem integrable_wInt (hv : SliceCore v) (r : ℝ) : Integrable (wInt v r) σplus := by
  refine integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ => ?_
  by_cases h : j = k
  · simp only [if_pos h]
    exact integrable_zero _ _ _
  · simp only [if_neg h]
    exact integrable_coord_inner_value_L_d hv r j k

/-- `W` is the integral of its pointwise integrand (finite sums distribute because every
term is separately integrable). -/
theorem W_eq_integral (hv : SliceCore v) (r : ℝ) :
    W v r = ∫ u : sphere (0 : E3) 1, wInt v r u ∂σplus := by
  simp only [W, wInt]
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun k _ => by
        by_cases h : j = k
        · simp only [if_pos h]; exact integrable_zero _ _ _
        · simp only [if_neg h]; exact integrable_coord_inner_value_L_d hv r j k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ (fun k _ => by
        by_cases h : j = k
        · simp only [if_pos h]; exact integrable_zero _ _ _
        · simp only [if_neg h]; exact integrable_coord_inner_value_L_d hv r j k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : j = k
  · simp [h]
  · simp only [if_neg h]

/-- The dominating integrand. -/
noncomputable def youngRHS (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) : ℝ :=
  (1/2 : ℝ) * (∑ k : Fin 3, ‖d v r u k‖ ^ 2) + (9/2 : ℝ) * ‖valueOutput v r u‖ ^ 2

theorem integrable_youngRHS (hv : SliceCore v) (r : ℝ) : Integrable (youngRHS v r) σplus :=
  ((integrable_gradsum hv r).const_mul _).add ((integrable_norm_sq_value hv r).const_mul _)

theorem integral_youngRHS (hv : SliceCore v) (r : ℝ) :
    (∫ u : sphere (0 : E3) 1, youngRHS v r u ∂σplus)
      = (1/2 : ℝ) * Egrad v r + (9/2 : ℝ) * E0 v r := by
  simp only [youngRHS]
  rw [integral_add ((integrable_gradsum hv r).const_mul _)
        ((integrable_norm_sq_value hv r).const_mul _), integral_const_mul, integral_const_mul]
  rfl

/-- **Target 2, conditional on the pointwise Young inequality.** -/
theorem remainder_bound_of_pointwise (hv : SliceCore v) (r : ℝ)
    (hpt : ∀ u : sphere (0 : E3) 1, |wInt v r u| ≤ youngRHS v r u) :
    |W v r| ≤ (1/2 : ℝ) * Egrad v r + (9/2 : ℝ) * E0 v r := by
  rw [W_eq_integral hv r, ← integral_youngRHS hv r]
  calc |∫ u : sphere (0 : E3) 1, wInt v r u ∂σplus|
      ≤ ∫ u : sphere (0 : E3) 1, |wInt v r u| ∂σplus := abs_integral_le_integral_abs
    _ ≤ ∫ u : sphere (0 : E3) 1, youngRHS v r u ∂σplus :=
        integral_mono (integrable_wInt hv r).abs (integrable_youngRHS hv r) hpt

end KWPrincipal034

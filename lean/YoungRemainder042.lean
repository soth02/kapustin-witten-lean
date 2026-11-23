import RInterface042

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWYoung042

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWFull042
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-!
# Conditional finite Young remainder (packet 042, helper B)

Purely finite real-arithmetic content.  No integrals, no measure theory, no reference to any
operator or sampled field.  Everything here is CONDITIONAL: `γ` is an abstract map constrained
only by additivity and norm preservation, and `p`, `q`, `x` are arbitrary vectors subject to
`‖q‖ ≤ ‖x‖`.  Nothing in this file asserts any energy inequality.
-/

/-- Pure real-number core.  From a triangle-type bound `P ≤ W + 2 X` on nonnegative reals,
two literal Young steps give `P ^ 2 / 4 - (3/2) X ^ 2 ≤ W ^ 2`. -/
theorem young_core {P W X : ℝ} (hP : 0 ≤ P) (hW : 0 ≤ W) (hX : 0 ≤ X)
    (h : P ≤ W + 2 * X) :
    P ^ 2 / 4 - (3/2 : ℝ) * X ^ 2 ≤ W ^ 2 := by
  -- Young step 1: square the triangle bound.
  have hfac1 : (0:ℝ) ≤ W + 2 * X - P := by linarith
  have hfac2 : (0:ℝ) ≤ W + 2 * X + P := by linarith
  have hsq : P ^ 2 ≤ (W + 2 * X) ^ 2 := by
    nlinarith [mul_nonneg hfac1 hfac2, hP, hW, hX]
  -- Young step 2: the exact inequality `4 a b ≤ 3 a ^ 2 + (4/3) b ^ 2`.
  have hyoung : 4 * W * X ≤ 3 * W ^ 2 + (4/3 : ℝ) * X ^ 2 := by
    nlinarith [sq_nonneg (W - (2/3 : ℝ) * X)]
  -- Combine: `P ^ 2 ≤ 4 W ^ 2 + (16/3) X ^ 2`, then `4/3 ≤ 3/2`.
  nlinarith [hsq, hyoung, sq_nonneg X, sq_nonneg W]

/-- Conditional finite Young remainder.  `γ` is any additive, norm-preserving self-map of
`ValueVec`; `p`, `q`, `x` are arbitrary with `‖q‖ ≤ ‖x‖`. -/
theorem youngRemainder042 {γ : ValueVec → ValueVec}
    (hγadd : ∀ a b : ValueVec, γ (a + b) = γ a + γ b)
    (hγnorm : ∀ a : ValueVec, ‖γ a‖ = ‖a‖)
    (p q x : ValueVec) (hq : ‖q‖ ≤ ‖x‖) :
    ‖p‖ ^ 2 / 4 - (3/2 : ℝ) * ‖x‖ ^ 2 ≤ ‖γ (p + q) + x‖ ^ 2 := by
  set w : ValueVec := γ (p + q) + x with hw
  -- `γ p = w - γ q - x`, from additivity of `γ`.
  have hgp : γ p = w - γ q - x := by
    rw [hw, hγadd p q]; abel
  -- Three triangle inequalities.
  have htri1 : ‖w - γ q - x‖ ≤ ‖w - γ q‖ + ‖x‖ := norm_sub_le _ _
  have htri2 : ‖w - γ q‖ ≤ ‖w‖ + ‖γ q‖ := norm_sub_le _ _
  have hpq : ‖p‖ ≤ ‖w‖ + 2 * ‖x‖ := by
    have hp : ‖p‖ = ‖w - γ q - x‖ := by rw [← hgp, hγnorm p]
    have hgq : ‖γ q‖ = ‖q‖ := hγnorm q
    rw [hp]
    linarith [htri1, htri2, hgq.le, hgq.ge, hq]
  exact young_core (norm_nonneg p) (norm_nonneg w) (norm_nonneg x) hpq

end KWYoung042

#print axioms KWYoung042.young_core
#print axioms KWYoung042.youngRemainder042

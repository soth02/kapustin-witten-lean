/-
Packet 038, helper A: structural algebra towards the annihilating cubic in `M²`
for the LITERAL accepted operator `KWSingular035.M`.

What is proved here (and ONLY this):
* `M2_expand` : the exact quadratic expansion of `M n (M n z)` in the three literal
  blocks `Mc, M0, M1` of `KWSingular035B.M_affine`, with the six coefficient monomials
  `1, n₀, n₁, n₀², n₀n₁, n₁²`.  This is the first step of the structural route.
* `cubic_coeff_expand` : the scalar coefficient identity
  `(u-1)(u² - (1+4s)u + 4s²) = u³ - (2+4s)u² + (1+4s+4s²)u - 4s²`,
  i.e. the exact coefficients the applied (pointwise) cubic must carry.

NOT proved here: the operator cubic itself.  See NOTE.md §"open" — the missing input is
the N-N Clifford relation at `formAct` level (only `KN_anticomm` is accepted upstream).
-/
import SingularEnergy037

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

namespace KWCubic038A

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B KWSingular037
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The objects -/

/-- The written route's `s = n₀² + n₁²`.  `M` does not depend on `n 2` at all. -/
noncomputable def sPar (n : E3) : ℝ := n 0 ^ 2 + n 1 ^ 2

/-- `M²` in applied (pointwise) form, for the literal accepted `KWSingular035.M`. -/
noncomputable def M2 (n : E3) (z : ValueVec) : ValueVec := M n (M n z)

theorem M2_def (n : E3) (z : ValueVec) : M2 n z = M n (M n z) := rfl

/-! ## 2. The quadratic expansion of `M²` in the literal blocks `Mc, M0, M1` -/

/-- **T1.** `M n (M n z)` expanded over the six monomials `1, n₀, n₁, n₀², n₀n₁, n₁²`
in the literal blocks of `KWSingular035B.M_affine`.  No sphere hypothesis. -/
theorem M2_expand (n : E3) (z : ValueVec) :
    M n (M n z)
      = Mc (Mc z) + n 0 • M0 (Mc z) + n 1 • M1 (Mc z)
        + n 0 • Mc (M0 z) + (n 0 * n 0) • M0 (M0 z) + (n 0 * n 1) • M1 (M0 z)
        + n 1 • Mc (M1 z) + (n 1 * n 0) • M0 (M1 z) + (n 1 * n 1) • M1 (M1 z) := by
  rw [M_affine n z, KWSingular037.M_add, KWSingular037.M_add, KWSingular037.M_smul,
    KWSingular037.M_smul, M_affine n (Mc z), M_affine n (M0 z), M_affine n (M1 z)]
  simp only [smul_add, smul_smul]
  abel

/-- The same expansion, stated for the packaged `M2`. -/
theorem M2_expand' (n : E3) (z : ValueVec) :
    M2 n z
      = Mc (Mc z) + n 0 • M0 (Mc z) + n 1 • M1 (Mc z)
        + n 0 • Mc (M0 z) + (n 0 * n 0) • M0 (M0 z) + (n 0 * n 1) • M1 (M0 z)
        + n 1 • Mc (M1 z) + (n 1 * n 0) • M0 (M1 z) + (n 1 * n 1) • M1 (M1 z) := by
  rw [M2_def]; exact M2_expand n z

/-! ## 3. The scalar coefficient identity of the target cubic -/

/-- **T2.** The exact coefficients of the target annihilating cubic:
`(u-1)(u² - (1+4s)u + 4s²) = u³ - (2+4s)u² + (1+4s+4s²)u - 4s²`. -/
theorem cubic_coeff_expand (s u : ℝ) :
    (u - 1) * (u ^ 2 - (1 + 4 * s) * u + 4 * s ^ 2)
      = u ^ 3 - (2 + 4 * s) * u ^ 2 + (1 + 4 * s + 4 * s ^ 2) * u - 4 * s ^ 2 := by
  ring

/-- The applied cubic that part 3 of the plan targets, as a `Prop`, for the literal `M`.
It is NOT proved in this file; it is recorded so that no later module can drift. -/
def CubicTarget : Prop :=
  ∀ (n : E3) (z : ValueVec),
    M2 n (M2 n (M2 n z)) - (2 + 4 * sPar n) • M2 n (M2 n z)
      + (1 + 4 * sPar n + 4 * sPar n ^ 2) • M2 n z - (4 * sPar n ^ 2) • z = 0

end KWCubic038A

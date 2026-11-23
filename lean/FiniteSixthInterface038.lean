/-
Packet 038, part 1: the frozen typed interface for the finite one-sixth certificate.

This file adds no new mathematics beyond the structural facts it proves.  It fixes, once, the
actual objects the packet-038 target is stated about, so that no later module can drift to a
model matrix:

* `Qfib n z`  : the ACTUAL fiber quadratic form `⟪z, M n (M n z) - A n (M n z)⟫_ℝ` appearing under
             the integral of the accepted `KWSingular035.EM`.
* `Bop n`    : the composite `A n ∘ M n`.
* `sPar n` : the written route's `s = n₀² + n₁²` (equal to `1 - (n 2)^2` on the unit sphere).
* `SixthTarget` : the exact primary target of the plan, as a `Prop`, with no spectral,
             positivity or matrix-correspondence hypothesis.

Everything is stated for the literal `KWSingular035.M` / `KWSingular035.A` of the accepted
review-035 interface, reached through the accepted review-037 objects staged in `deps37/lib`.
-/
import SingularEnergy037

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWFinite038

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B KWSingular037
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The actual fiber objects -/

/-- The written route's `s = n₀² + n₁²`.  On the unit sphere this is `1 - h²` with `h = n 2`. -/
noncomputable def sPar (n : E3) : ℝ := n 0 ^ 2 + n 1 ^ 2

/-- `B n = A n ∘ M n`, the operator the written route calls `B`. -/
noncomputable def Bop (n : E3) (z : ValueVec) : ValueVec := A n (M n z)

/-- **The actual fiber quadratic form** under the integrand of `KWSingular035.EM`. -/
noncomputable def Qfib (n : E3) (z : ValueVec) : ℝ :=
  ⟪z, M n (M n z) - A n (M n z)⟫_ℝ

/-- The literal integrand bridge: `Qfib` is exactly what `EM` integrates, before dividing by `h²`. -/
theorem EM_integrand (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    ⟪valueOutput v r u,
      M (u : E3) (M (u : E3) (valueOutput v r u))
        - A (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
      = Qfib (u : E3) (valueOutput v r u) := rfl

/-- **The primary target of packet 038**, with no spectral or positivity hypothesis. -/
def SixthTarget : Prop :=
  ∀ n : E3, ‖n‖ = 1 → ∀ z : ValueVec, 0 ≤ Qfib n z + n 2 ^ 2 / 6 * ‖z‖ ^ 2

/-! ## 2. Linearity of the actual `A` -/

theorem gammaFiber_add (n : E3) (x y : ValueVec) :
    gammaFiber n (x + y) = gammaFiber n x + gammaFiber n y := by
  simp only [KWAngularOperator.gammaFiber, KWPotentialSymmetry.formAct_add, smul_add]
  exact Finset.sum_add_distrib

theorem gammaFiber_smul (n : E3) (c : ℝ) (x : ValueVec) :
    gammaFiber n (c • x) = c • gammaFiber n x := by
  simp only [KWAngularOperator.gammaFiber, KWPotentialSymmetry.formAct_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm (n j) c _

theorem A_add (n : E3) (x y : ValueVec) : A n (x + y) = A n x + A n y := by
  simp only [KWSingular035.A, KWPotentialSymmetry.formAct_add, gammaFiber_add, smul_add]
  abel

theorem A_smul (n : E3) (c : ℝ) (x : ValueVec) : A n (c • x) = c • A n x := by
  simp only [KWSingular035.A, KWPotentialSymmetry.formAct_smul, gammaFiber_smul, smul_sub]
  rw [smul_comm (n 2) c]

theorem Bop_add (n : E3) (x y : ValueVec) : Bop n (x + y) = Bop n x + Bop n y := by
  simp only [Bop, KWSingular037.M_add, A_add]

theorem Bop_smul (n : E3) (c : ℝ) (x : ValueVec) : Bop n (c • x) = c • Bop n x := by
  simp only [Bop, KWSingular037.M_smul, A_smul]

/-! ## 3. Skew-adjointness of the actual `A` -/

/-- `Γ(n)` is skew-adjoint: it is a real combination of the skew `K j`. -/
theorem gammaFiber_skew (n : E3) (x y : ValueVec) :
    ⟪gammaFiber n x, y⟫_ℝ = -⟪x, gammaFiber n y⟫_ℝ := by
  simp only [KWAngularOperator.gammaFiber, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, KWPotentialSymmetry.inner_formAct_K, mul_neg, Finset.sum_neg_distrib]

/-- **`A n` is skew-adjoint.**  `A n = K₂ - n₂ Γ(n)` and both blocks are skew. -/
theorem A_skew (n : E3) (x y : ValueVec) : ⟪A n x, y⟫_ℝ = -⟪x, A n y⟫_ℝ := by
  simp only [KWSingular035.A, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, KWPotentialSymmetry.inner_formAct_K, gammaFiber_skew]
  ring

/-- Immediate consequence: the `A`-diagonal vanishes. -/
theorem A_diag_zero (n : E3) (x : ValueVec) : ⟪x, A n x⟫_ℝ = 0 := by
  have h := A_skew n x x
  rw [real_inner_comm] at h
  linarith

/-! ## 4. The `Q` decomposition -/

/-- **`Qfib n z = ‖M n z‖² - ⟪z, Bop n z⟫`.**  The first term is the nonnegative square supplied by
`M_selfAdjoint`; the whole packet-038 problem is the second, possibly negative, term. -/
theorem Qfib_eq (n : E3) (z : ValueVec) : Qfib n z = ‖M n z‖ ^ 2 - ⟪z, Bop n z⟫_ℝ := by
  simp only [Qfib, Bop, inner_sub_right]
  congr 1
  rw [← KWSingular035I.M_selfAdjoint n z (M n z), real_inner_self_eq_norm_sq]

/-- The exact reformulation of the target used by the finite route. -/
theorem sixthTarget_iff :
    SixthTarget ↔ ∀ n : E3, ‖n‖ = 1 → ∀ z : ValueVec,
      ⟪z, Bop n z⟫_ℝ ≤ ‖M n z‖ ^ 2 + n 2 ^ 2 / 6 * ‖z‖ ^ 2 := by
  constructor
  · intro h n hn z
    have := h n hn z
    rw [Qfib_eq] at this
    linarith
  · intro h n hn z
    have := h n hn z
    rw [Qfib_eq]
    linarith

/-! ## 5. `s` on the unit sphere -/

theorem norm_sq_E3 (n : E3) : ‖n‖ ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three, sq_abs]

theorem sPar_eq (n : E3) (hn : ‖n‖ = 1) : sPar n = 1 - n 2 ^ 2 := by
  have h := norm_sq_E3 n
  rw [hn] at h
  simp only [sPar]
  linarith

theorem sPar_nonneg (n : E3) : 0 ≤ sPar n := by
  simp only [sPar]; positivity

theorem sPar_le_one (n : E3) (hn : ‖n‖ = 1) : sPar n ≤ 1 := by
  rw [sPar_eq n hn]; nlinarith [sq_nonneg (n 2)]

end KWFinite038

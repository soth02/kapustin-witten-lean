/-
Packet 039, part 4: the structural identity for `M²` of the LITERAL accepted `KWSingular035.M`.

    M² = (1+s) − (1−s) P₀ + N₀N₁ ad(v) − N₀N₂ ad(u) + s N₁N₂ ad(e₀),   s = n₀² + n₁².

Ingredients, all proved in this packet or accepted upstream:
* `M_compact`              (part 2)  — `M n = N₀ ad(e₀) + N₁ ad(u) + N₂ ad(v)`.
* the six Clifford relations (part 1) — `N i ² = −1`, `N i N j = − N j N i`.
* `lieAct_jacobi`          (part 2)  — `[ad a, ad b] = ad (a × b)`.
* `lieSum_sq`              (part 3)  — `ad(e₀)² + ad(u)² + ad(v)² = (1−s) P₀ − (1+s)`.
* `formAct_lieAct`         (accepted review-018) — the two actions commute.

This discharges the `Prop` recorded as `KWClifford039.M2Structure` in part 2.  It does NOT
prove the annihilating cubic `KWCubic038A.CubicTarget`, and it does NOT prove the open
hypothesis `hLow` of `KWFinite038.sixthTarget_of_spectralLowerBound`.
-/
import LieSquareSum039

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace KWClifford039

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B KWSingular037
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The three cross products of the seeds -/

theorem bracket_e_u (n : E3) : bracket ![1, 0, 0] (uSeed n) = vSeed n := by
  funext k; fin_cases k <;> simp [bracket, uSeed, vSeed]

theorem bracket_e_v (n : E3) :
    bracket ![1, 0, 0] (vSeed n) = (-1 : ℝ) • uSeed n := by
  funext k; fin_cases k <;> simp [bracket, uSeed, vSeed]

theorem bracket_u_v (n : E3) :
    bracket (uSeed n) (vSeed n) = (n 0 ^ 2 + n 1 ^ 2) • (![1, 0, 0] : Fin 3 → ℝ) := by
  funext k; fin_cases k <;> simp [bracket, uSeed, vSeed] <;> ring

/-! ## 2. Two generic reduction steps -/

theorem formAct_sub' (Mt : Fin 8 → Fin 8 → ℝ) (y y' : ValueVec) :
    formAct Mt (y - y') = formAct Mt y - formAct Mt y' := by
  rw [sub_eq_add_neg, KWPotentialSymmetry.formAct_add, KWPotentialSymmetry.formAct_neg,
    ← sub_eq_add_neg]

/-- A diagonal term collapses by `N i ² = −1`. -/
theorem diag_term (i : Fin 4) (a : Fin 3 → ℝ) (x : ValueVec)
    (hsq : ∀ y : ValueVec, formAct (N i) (formAct (N i) y) = -y) :
    formAct (N i) (lieAct a (formAct (N i) (lieAct a x))) = - lieAct a (lieAct a x) := by
  rw [← KWPotentialSymmetry.formAct_lieAct, hsq]

/-- An off-diagonal PAIR collapses to a single commutator term. -/
theorem pair_term (i j : Fin 4) (a b : Fin 3 → ℝ) (x : ValueVec)
    (hij : ∀ y : ValueVec, formAct (N j) (formAct (N i) y) = - formAct (N i) (formAct (N j) y)) :
    formAct (N i) (lieAct a (formAct (N j) (lieAct b x)))
      + formAct (N j) (lieAct b (formAct (N i) (lieAct a x)))
      = formAct (N i) (formAct (N j) (lieAct (bracket a b) x)) := by
  rw [← KWPotentialSymmetry.formAct_lieAct, ← KWPotentialSymmetry.formAct_lieAct, hij,
    ← lieAct_jacobi, formAct_sub', formAct_sub']
  abel

/-! ## 3. The structural identity -/

/-- **`M2Structure` is proved for the literal accepted `KWSingular035.M`.** -/
theorem m2Structure : M2Structure := by
  intro n x
  have hd0 := diag_term 0 ![1, 0, 0] x formAct_N0_sq
  have hd1 := diag_term 1 (uSeed n) x formAct_N1_sq
  have hd2 := diag_term 2 (vSeed n) x formAct_N2_sq
  have hp01 := pair_term 0 1 ![1, 0, 0] (uSeed n) x
    (fun y => by rw [formAct_N0_N1_anticomm, neg_neg])
  have hp02 := pair_term 0 2 ![1, 0, 0] (vSeed n) x
    (fun y => by rw [formAct_N0_N2_anticomm, neg_neg])
  have hp12 := pair_term 1 2 (uSeed n) (vSeed n) x
    (fun y => by rw [formAct_N1_N2_anticomm, neg_neg])
  rw [bracket_e_u] at hp01
  rw [bracket_e_v, KWPotentialSymmetry.lieAct_smul_left] at hp02
  rw [bracket_u_v, KWPotentialSymmetry.lieAct_smul_left] at hp12
  have hsum := lieSum_sq n x
  have hexp : M n (M n x)
      = (formAct (N 0) (lieAct ![1, 0, 0] (formAct (N 0) (lieAct ![1, 0, 0] x)))
          + formAct (N 1) (lieAct (uSeed n) (formAct (N 1) (lieAct (uSeed n) x)))
          + formAct (N 2) (lieAct (vSeed n) (formAct (N 2) (lieAct (vSeed n) x))))
        + (formAct (N 0) (lieAct ![1, 0, 0] (formAct (N 1) (lieAct (uSeed n) x)))
            + formAct (N 1) (lieAct (uSeed n) (formAct (N 0) (lieAct ![1, 0, 0] x))))
        + (formAct (N 0) (lieAct ![1, 0, 0] (formAct (N 2) (lieAct (vSeed n) x)))
            + formAct (N 2) (lieAct (vSeed n) (formAct (N 0) (lieAct ![1, 0, 0] x))))
        + (formAct (N 1) (lieAct (uSeed n) (formAct (N 2) (lieAct (vSeed n) x)))
            + formAct (N 2) (lieAct (vSeed n) (formAct (N 1) (lieAct (uSeed n) x)))) := by
    rw [M_compact n (M n x), M_compact n x]
    simp only [KWPotentialSymmetry.lieAct_add_right, KWPotentialSymmetry.formAct_add]
    abel
  rw [hexp, hd0, hd1, hd2, hp01, hp02, hp12,
    KWPotentialSymmetry.formAct_smul, KWPotentialSymmetry.formAct_smul,
    KWPotentialSymmetry.formAct_smul, KWPotentialSymmetry.formAct_smul]
  rw [show (-(lieAct ![1, 0, 0] (lieAct ![1, 0, 0] x))
        + -(lieAct (uSeed n) (lieAct (uSeed n) x))
        + -(lieAct (vSeed n) (lieAct (vSeed n) x)))
      = -(lieAct ![1, 0, 0] (lieAct ![1, 0, 0] x)
          + lieAct (uSeed n) (lieAct (uSeed n) x)
          + lieAct (vSeed n) (lieAct (vSeed n) x)) by abel, hsum]
  module

end KWClifford039

#print axioms KWClifford039.m2Structure

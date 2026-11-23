/-
Packet 039, part 1: the N-N Clifford relations for the LITERAL accepted tables,
at matrix level and at `formAct` level.

Packet 038 (`src/SingularCubic038.lean`, header note) recorded the obstruction to the
annihilating cubic as:

    "the missing input is the N-N Clifford relation at `formAct` level
     (only `KN_anticomm` is accepted upstream)."

This file supplies exactly that input.  It is proved in precisely the shape of the accepted
`KWAngularFinite.KN_anticomm` (review-017): a finite integer identity on the literal 8x8
tables `N0 N1 N2 N3`, discharged by `fin_cases` + `norm_num`, then transported to the fiber
by the accepted `formAct_formAct` / `formAct_addMatrix` / `formAct_diag` / `formAct_zeroMatrix`
plumbing of review-018, exactly as `formAct_K_N_anticomm` is.

NOTHING beyond the Clifford relations is claimed here.  In particular this file does NOT
prove `KWCubic038A.CubicTarget`, and does NOT prove the open hypothesis

    hLow : forall z, muMinus (n 2) * ||z||^2 <= ||M n z||^2

of `KWFinite038.sixthTarget_of_spectralLowerBound`.  See RESULT.md for the exact status.

The relations proved here were first checked as exact integer matrix identities in
`computation/fiber_algebra_039.py` (all 16 pairs, residual 0), together with the downstream
structural identity for `M^2` and the annihilating cubic (residual 0 over Z[n0,n1]) and four
coefficient-mutation controls with explicitly nonzero residuals.
-/
import SingularEnergy037

set_option autoImplicit false
set_option maxHeartbeats 4000000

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

/-! ## 1. The sixteen finite integer identities `{N i, N j} = -2 δ_ij`

Each is the exact analogue of the accepted `KWAngularFinite.KN_ij`, with the same tactic. -/

theorem NN_00 (a b : Fin 8) :
    (∑ l, N 0 a l * N 0 l b) + ∑ l, N 0 a l * N 0 l b
      = if a = b then (-2 : ℝ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [N, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num

theorem NN_11 (a b : Fin 8) :
    (∑ l, N 1 a l * N 1 l b) + ∑ l, N 1 a l * N 1 l b
      = if a = b then (-2 : ℝ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [N, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num

theorem NN_22 (a b : Fin 8) :
    (∑ l, N 2 a l * N 2 l b) + ∑ l, N 2 a l * N 2 l b
      = if a = b then (-2 : ℝ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [N, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num

theorem NN_01 (a b : Fin 8) :
    (∑ l, N 0 a l * N 1 l b) + ∑ l, N 1 a l * N 0 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [N, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num

theorem NN_02 (a b : Fin 8) :
    (∑ l, N 0 a l * N 2 l b) + ∑ l, N 2 a l * N 0 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [N, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num

theorem NN_12 (a b : Fin 8) :
    (∑ l, N 1 a l * N 2 l b) + ∑ l, N 2 a l * N 1 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [N, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num

/-! ## 2. Transport to the fiber, exactly as `formAct_K_N_anticomm` (review-018) -/

theorem formAct_N_N_diag (i : Fin 4) (z : ValueVec)
    (h : ∀ a b : Fin 8, (∑ l, N i a l * N i l b) + ∑ l, N i a l * N i l b
          = if a = b then (-2 : ℝ) else 0) :
    formAct (N i) (formAct (N i) z) + formAct (N i) (formAct (N i) z) = (-2 : ℝ) • z := by
  have hm : (fun a b => (∑ l : Fin 8, N i a l * N i l b) + ∑ l : Fin 8, N i a l * N i l b)
      = fun a b => if a = b then (-2 : ℝ) else 0 := by
    funext a b; exact h a b
  rw [formAct_formAct, ← formAct_addMatrix, hm, formAct_diag]

theorem formAct_N_N_off (i j : Fin 4) (z : ValueVec)
    (h : ∀ a b : Fin 8, (∑ l, N i a l * N j l b) + ∑ l, N j a l * N i l b = 0) :
    formAct (N i) (formAct (N j) z) + formAct (N j) (formAct (N i) z) = 0 := by
  have hm : (fun a b => (∑ l : Fin 8, N i a l * N j l b) + ∑ l : Fin 8, N j a l * N i l b)
      = fun _ _ => (0 : ℝ) := by
    funext a b; exact h a b
  rw [formAct_formAct, formAct_formAct, ← formAct_addMatrix, hm, formAct_zeroMatrix]

/-- **`N 0` squares to `-1` on the fiber.** -/
theorem formAct_N0_sq (z : ValueVec) : formAct (N 0) (formAct (N 0) z) = -z := by
  have h := formAct_N_N_diag 0 z NN_00
  have h2 : (2 : ℝ) • formAct (N 0) (formAct (N 0) z) = (2 : ℝ) • (-z) := by
    rw [two_smul, h]; module
  exact smul_right_injective ValueVec (by norm_num : (2 : ℝ) ≠ 0) h2

/-- **`N 1` squares to `-1` on the fiber.** -/
theorem formAct_N1_sq (z : ValueVec) : formAct (N 1) (formAct (N 1) z) = -z := by
  have h := formAct_N_N_diag 1 z NN_11
  have h2 : (2 : ℝ) • formAct (N 1) (formAct (N 1) z) = (2 : ℝ) • (-z) := by
    rw [two_smul, h]; module
  exact smul_right_injective ValueVec (by norm_num : (2 : ℝ) ≠ 0) h2

/-- **`N 2` squares to `-1` on the fiber.** -/
theorem formAct_N2_sq (z : ValueVec) : formAct (N 2) (formAct (N 2) z) = -z := by
  have h := formAct_N_N_diag 2 z NN_22
  have h2 : (2 : ℝ) • formAct (N 2) (formAct (N 2) z) = (2 : ℝ) • (-z) := by
    rw [two_smul, h]; module
  exact smul_right_injective ValueVec (by norm_num : (2 : ℝ) ≠ 0) h2

/-- **`N 0` and `N 1` anticommute on the fiber.** -/
theorem formAct_N0_N1_anticomm (z : ValueVec) :
    formAct (N 0) (formAct (N 1) z) = - formAct (N 1) (formAct (N 0) z) :=
  add_eq_zero_iff_eq_neg.mp (formAct_N_N_off 0 1 z NN_01)

/-- **`N 0` and `N 2` anticommute on the fiber.** -/
theorem formAct_N0_N2_anticomm (z : ValueVec) :
    formAct (N 0) (formAct (N 2) z) = - formAct (N 2) (formAct (N 0) z) :=
  add_eq_zero_iff_eq_neg.mp (formAct_N_N_off 0 2 z NN_02)

/-- **`N 1` and `N 2` anticommute on the fiber.** -/
theorem formAct_N1_N2_anticomm (z : ValueVec) :
    formAct (N 1) (formAct (N 2) z) = - formAct (N 2) (formAct (N 1) z) :=
  add_eq_zero_iff_eq_neg.mp (formAct_N_N_off 1 2 z NN_12)

end KWClifford039

#print axioms KWClifford039.NN_00
#print axioms KWClifford039.NN_01
#print axioms KWClifford039.formAct_N0_sq
#print axioms KWClifford039.formAct_N1_N2_anticomm

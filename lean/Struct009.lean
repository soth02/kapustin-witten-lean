/-
Branch actual-current-calculus-009, part 1: the three ACTUAL structural facts.

  B096 h i j = B096 h j i,  X096 h i j = -X096 h j i,  Z096 h i j = -Z096 h j i,
  for every 0 < h < 1 and every i j : Fin 24.

No matrix product is recomputed.  The accepted universal correspondences
(`KWDiagAll098.B096_eq_Btab097`, `KWCoupAll097X.X096_eq_Xtab097`,
`KWCoupAll097.Z096_eq_Ztab097`) transport each actual entry to the frozen 097
table; the symmetry/skewness is then a finite identity of the table.

X and Z are skew as free two-variable expressions (`ring`).  B is symmetric ONLY
on the physical curve: 24 of the 576 ordered entry pairs need `s^2 = 1 - h^2`,
in exactly two shapes.  `sq096 h = Real.sqrt (1 - h^2)` supplies it.
-/
import CoefficientJoin098
import CouplingXAll097
import CouplingZAll097
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace KWStruct009

open KWPhysK2096 KWSparse097

/-! ### The two facts about the actual radius on the interior meridian -/

theorem sq096_sq009 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) : (sq096 h) ^ 2 = 1 - h ^ 2 := by
  have hnn : (0 : ℝ) ≤ 1 - h ^ 2 := by nlinarith
  simpa [sq096] using Real.sq_sqrt hnn

theorem sq096_pos009 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) : 0 < sq096 h := by
  have hp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  simpa [sq096] using Real.sqrt_pos.mpr hp

/-! ### The only two off-symmetric entry shapes of `Btab097N` -/

theorem shapeA009 {h s : ℝ} (hs : s ≠ 0) (hsq : s ^ 2 = 1 - h ^ 2) :
    s / 2 = -h ^ 2 / s - s / 2 + 1 / s := by
  have hh : h ^ 2 = 1 - s ^ 2 := by linarith
  rw [hh]; field_simp; ring

theorem shapeB009 {h s : ℝ} (hs : s ≠ 0) (hsq : s ^ 2 = 1 - h ^ 2) :
    h ^ 2 / s + s / 2 - 1 / s = -s / 2 := by
  have hh : h ^ 2 = 1 - s ^ 2 := by linarith
  rw [hh]; field_simp; ring

/-! ### The finite table facts -/

theorem BtabN_symm009 {h s : ℝ} (hs : s ≠ 0) (hsq : s ^ 2 = 1 - h ^ 2) (i j : Fin 24) :
    Btab097N i.val j.val h s = Btab097N j.val i.val h s := by
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | exact shapeA009 hs hsq
      | exact shapeB009 hs hsq
      | exact (shapeA009 hs hsq).symm
      | exact (shapeB009 hs hsq).symm

/-- The only four nonzero entry shapes of `Xtab097N` / `Ztab097N`; `ring` cannot see
through the generated matcher, so the reduced identity is supplied explicitly. -/
theorem xsh1009 (h s : ℝ) : -h ^ 2 / s + 1 / s = -(h ^ 2 / s - 1 / s) := by ring

theorem xsh2009 (h s : ℝ) : h ^ 2 / s - 1 / s = -(-h ^ 2 / s + 1 / s) := by ring

theorem zsh1009 (h s : ℝ) : -h / s = -(h / s) := by ring

theorem zsh2009 (h s : ℝ) : h / s = -(-h / s) := by ring

theorem XtabN_skew009 (h s : ℝ) (i j : Fin 24) :
    Xtab097N i.val j.val h s = -Xtab097N j.val i.val h s := by
  fin_cases i <;> fin_cases j <;>
    first
      | exact neg_zero.symm
      | rfl
      | exact (neg_neg _).symm
      | exact xsh1009 h s
      | exact xsh2009 h s

theorem ZtabN_skew009 (h s : ℝ) (i j : Fin 24) :
    Ztab097N i.val j.val h s = -Ztab097N j.val i.val h s := by
  fin_cases i <;> fin_cases j <;>
    first
      | exact neg_zero.symm
      | rfl
      | exact (neg_neg _).symm
      | exact zsh1009 h s
      | exact zsh2009 h s

/-! ### The three ACTUAL structural theorems -/

/-- **Child D structural fact 1.**  The actual `B` block is symmetric. -/
theorem actual_B_symm009 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    B096 h i j = B096 h j i := by
  have hm1 : (-1 : ℝ) < h := by linarith
  have hs : sq096 h ≠ 0 := (sq096_pos009 hm1 h1).ne'
  have hsq : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq009 hm1 h1
  rw [KWDiagAll098.B096_eq_Btab097 h0 h1 i j, KWDiagAll098.B096_eq_Btab097 h0 h1 j i]
  exact BtabN_symm009 hs hsq i j

/-- **Child D structural fact 2.**  The actual `X` block is skew. -/
theorem actual_X_skew009 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    X096 h i j = -X096 h j i := by
  have hm1 : (-1 : ℝ) < h := by linarith
  rw [KWCoupAll097X.X096_eq_Xtab097 hm1 h1 i j, KWCoupAll097X.X096_eq_Xtab097 hm1 h1 j i]
  exact XtabN_skew009 h (sq096 h) i j

/-- **Child D structural fact 3.**  The actual `Z` block is skew. -/
theorem actual_Z_skew009 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    Z096 h i j = -Z096 h j i := by
  have hm1 : (-1 : ℝ) < h := by linarith
  rw [KWCoupAll097.Z096_eq_Ztab097 hm1 h1 i j, KWCoupAll097.Z096_eq_Ztab097 hm1 h1 j i]
  exact ZtabN_skew009 h (sq096 h) i j

end KWStruct009

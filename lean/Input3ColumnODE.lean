import Input3CorrectedColumns
import GmOffDiagJump166
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open GmOffDiagSym159 Input3SeparatedKernel Input3CorrectedColumns
set_option autoImplicit false
noncomputable section

namespace Input3ColumnODE

def ColumnEq (a L y : ℝ) (f g : ℝ → ℝ) : Prop :=
  HasDerivAt f (a / y * f y + L * g y) y ∧
  HasDerivAt g (L * f y - a / y * g y) y

theorem regular_eq (a : ℕ) (ha : a = 1 ∨ a = 2) {v : ℝ} (hv : 0 < v) :
    ColumnEq a 1 v (Rp a) (Rm a) := by
  have hx := hasDerivAt_id' v
  have h1 := Real.hasDerivAt_sinh v
  have h2 := (Real.hasDerivAt_cosh v).sub (h1.div hx hv.ne')
  have h3 := (h1.sub (((Real.hasDerivAt_cosh v).const_mul 3).div hx hv.ne')).add
    ((h1.const_mul 3).div (hx.pow 2) (pow_ne_zero 2 hv.ne'))
  rcases ha with rfl | rfl <;> constructor
  · apply h1.congr_deriv
    simp only [Rp, Rm, if_pos rfl, show ¬ (2 : ℕ) = 1 by decide, if_false, Nat.cast_one, Nat.cast_ofNat, one_mul]; field_simp [hv.ne']
  · apply h2.congr_deriv
    simp only [Rp, Rm, if_pos rfl, show ¬ (2 : ℕ) = 1 by decide, if_false, Nat.cast_one, Nat.cast_ofNat, one_mul]; field_simp [hv.ne']; ring
  · apply h2.congr_deriv
    simp only [Rp, Rm, if_pos rfl, show ¬ (2 : ℕ) = 1 by decide, if_false, Nat.cast_one, Nat.cast_ofNat, one_mul]; field_simp [hv.ne']; ring
  · apply h3.congr_deriv
    simp only [Rp, Rm, if_pos rfl, show ¬ (2 : ℕ) = 1 by decide, if_false, Nat.cast_one, Nat.cast_ofNat, one_mul]; field_simp [hv.ne']; ring

theorem decaying_eq (a : ℕ) (ha : a = 1 ∨ a = 2) {v : ℝ} (hv : 0 < v) :
    ColumnEq a 1 v (Vp a) (Vm a) := by
  have hx := hasDerivAt_id' v
  have hE := (Real.hasDerivAt_exp (-v)).comp v hx.neg
  have h1 := ((hasDerivAt_const v (1 : ℝ)).div hx hv.ne').const_add 1
  have h2 := (h1.neg).mul hE
  have h3 := (((hasDerivAt_const v (3 : ℝ)).div hx hv.ne').const_add 1).add
    ((hasDerivAt_const v (3 : ℝ)).div (hx.pow 2) (pow_ne_zero 2 hv.ne'))
  rcases ha with rfl | rfl <;> constructor
  · apply hE.congr_deriv
    simp [Vp, Vm]; field_simp [hv.ne']; ring
  · apply h2.congr_deriv
    simp [Vp, Vm]; field_simp [hv.ne']; ring
  · apply (h1.mul hE).congr_deriv
    simp [Vp, Vm]; field_simp [hv.ne']; ring
  · apply (h3.neg.mul hE).congr_deriv
    simp [Vp, Vm]; field_simp [hv.ne']; ring

theorem scale {a L y : ℝ} {f g : ℝ → ℝ} (h : ColumnEq a 1 (L*y) f g)
    (hL : 0 < L) (hy : 0 < y) :
    ColumnEq a L y (fun t => f (L*t)) (fun t => g (L*t)) := by
  have hd : HasDerivAt (fun t : ℝ => L*t) L y := by simpa using (hasDerivAt_id y).const_mul L
  constructor
  · apply (h.1.comp y hd).congr_deriv; field_simp [ne_of_gt hL, ne_of_gt hy]; ring
  · apply (h.2.comp y hd).congr_deriv; field_simp [ne_of_gt hL, ne_of_gt hy]; ring

theorem mul_const {a L y : ℝ} {f g : ℝ → ℝ} (h : ColumnEq a L y f g) (c : ℝ) :
    ColumnEq a L y (fun t => f t*c) (fun t => g t*c) := by
  constructor
  · apply (h.1.mul_const c).congr_deriv; ring
  · apply (h.2.mul_const c).congr_deriv; ring

theorem sub {a L y : ℝ} {f g u v : ℝ → ℝ} (h : ColumnEq a L y f g) (h' : ColumnEq a L y u v) :
    ColumnEq a L y (fun t => f t-u t) (fun t => g t-v t) := by
  constructor
  · apply (h.1.sub h'.1).congr_deriv; ring
  · apply (h.2.sub h'.2).congr_deriv; ring

/-- The branch is fixed before differentiating. This permits evaluation at either
one-sided extension too, and keeps the source height constant. -/
def branchBlock (upper : Bool) (n : Lattice) (a : ℕ) (y s : ℝ) : Block :=
  let L := lam n
  let half := if upper then outer (decaying a (L*y)) (sourceCovector (regular a (L*s)))
              else outer (regular a (L*y)) (sourceCovector (decaying a (L*s)))
  half - qa a L • outer (regular a (L*y)) (sourceCovector (regular a (L*s)))

theorem branch_column (upper : Bool) (n : Lattice) (hn : n ≠ 0) (a : ℕ) (ha : a=1 ∨ a=2)
    {y : ℝ} (hy : 0 < y) (s : ℝ) (b : Fin 2) :
    ColumnEq a (lam n) y (fun t => branchBlock upper n a t s 0 b)
      (fun t => branchBlock upper n a t s 1 b) := by
  have hL := GmOffDiagJump166.lam_pos166 n hn
  have hR := scale (regular_eq a ha (mul_pos hL hy)) hL hy
  have hV := scale (decaying_eq a ha (mul_pos hL hy)) hL hy
  let r := sourceCovector (regular a (lam n*s)) b
  let v := sourceCovector (decaying a (lam n*s)) b
  have hcorr := mul_const (mul_const hR r) (qa a (lam n))
  cases upper
  · simpa only [branchBlock, Bool.false_eq_true, if_false, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, outer, regular, Matrix.cons_val_zero, Matrix.cons_val_one, r, v,
      mul_comm (qa a (lam n))] using sub (mul_const hR v) hcorr
  · simpa only [branchBlock, if_true, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      outer, regular, decaying, Matrix.cons_val_zero, Matrix.cons_val_one, r, v,
      mul_comm (qa a (lam n))] using sub (mul_const hV r) hcorr

theorem assembled_branch (upper : Bool) (n : Lattice) (a : ℕ) (y s : ℝ) :
    assemble n a (branchBlock upper n a y s) =
      if upper then kPlusBlk n a y s else kMinusBlk n a y s := by
  cases upper <;> simp only [assemble, branchBlock, Bool.false_eq_true, if_false, if_true,
    kPlusBlk, kMinusBlk, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    outer, regular, decaying, sourceCovector, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring_nf

end Input3ColumnODE


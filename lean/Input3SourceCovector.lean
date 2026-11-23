import Input3ColumnODE

open GmOffDiagSym159 Input3SeparatedKernel Input3CorrectedColumns Input3ColumnODE
set_option autoImplicit false
noncomputable section

namespace Input3SourceHeight

def RowEq (a L s : ℝ) (f g : ℝ → ℝ) : Prop :=
  HasDerivAt f (-(a/s*f s + L*g s)) s ∧
  HasDerivAt g (a/s*g s - L*f s) s

theorem dual_row {a L s : ℝ} {f g : ℝ → ℝ} (h : ColumnEq a L s f g) :
    RowEq a L s g (fun t => - f t) := by
  constructor
  · apply h.2.congr_deriv
    ring
  · apply h.1.neg.congr_deriv
    ring

theorem row_scale {a L s : ℝ} {f g : ℝ → ℝ} (h : RowEq a L s f g) (c : ℝ) :
    RowEq a L s (fun t => c * f t) (fun t => c * g t) := by
  constructor
  · apply (h.1.const_mul c).congr_deriv
    ring
  · apply (h.2.const_mul c).congr_deriv
    ring

theorem row_sub {a L s : ℝ} {f g u v : ℝ → ℝ} (h : RowEq a L s f g)
    (h' : RowEq a L s u v) :
    RowEq a L s (fun t => f t-u t) (fun t => g t-v t) := by
  constructor
  · apply (h.1.sub h'.1).congr_deriv
    ring
  · apply (h.2.sub h'.2).congr_deriv
    ring

theorem branch_row (upper : Bool) (n : Lattice) (hn : n ≠ 0) (a : ℕ) (ha : a=1 ∨ a=2)
    (y : ℝ) {s : ℝ} (hs : 0 < s) (b : Fin 2) :
    RowEq a (lam n) s (fun t => branchBlock upper n a y t b 0)
      (fun t => branchBlock upper n a y t b 1) := by
  have hL := GmOffDiagJump166.lam_pos166 n hn
  have hR := dual_row (scale (regular_eq a ha (mul_pos hL hs)) hL hs)
  have hV := dual_row (scale (decaying_eq a ha (mul_pos hL hs)) hL hs)
  let r := regular a (lam n*y) b
  let v := decaying a (lam n*y) b
  have hcorr := row_scale (row_scale hR r) (qa a (lam n))
  cases upper
  · simpa only [branchBlock, Bool.false_eq_true, if_false, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, outer, sourceCovector, regular, decaying, Matrix.cons_val_zero,
      Matrix.cons_val_one, r] using row_sub (row_scale hV r) hcorr
  · simpa only [branchBlock, if_true, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, outer, sourceCovector, regular, decaying, Matrix.cons_val_zero,
      Matrix.cons_val_one, r, v] using row_sub (row_scale hR v) hcorr

end Input3SourceHeight

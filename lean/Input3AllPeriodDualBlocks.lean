import Input3AllPeriodModes
import Input3SourceHeight

open GmOffDiagSym159 Input3SeparatedKernel Input3CorrectedColumns Input3ColumnODE
open Input3SourceHeight (RowEq row_scale row_sub dual_row)
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

theorem generator_scale (k : ℕ) (n : Lattice) {s : ℝ} (hs : 0<s) :
    generator k n s = ((scale k:ℝ):ℂ) • Input3SourceHeight.generator n (scale k*s) := by
  rw [generator,Input3SourceHeight.generator,symbol_scale,smul_add,smul_smul]
  have hk : (scale k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos k).ne'
  have ht : (s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs.ne'
  congr 1
  congr 1
  push_cast
  field_simp

theorem right_block (k : ℕ) (n : Lattice) (hn : n≠0) (a : ℕ) (ha : a=1 ∨ a=2)
    {s : ℝ} (hs : 0<s) (p q r t : ℝ) :
    -(blk n a p q r t * generator k n s) =
      blk n a (-(a/s*p+radius k n*q)) (a/s*q-radius k n*p) (-(a/s*r+radius k n*t)) (a/s*t-radius k n*r) := by
  rw [generator_scale k n hs,Matrix.mul_smul,←smul_neg,Input3SourceHeight.right_block n hn a ha]
  ext i j
  simp only [blk,radius,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  push_cast
  have hk : (scale k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos k).ne'
  have ht : (s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp [hk,ht]
  ring

theorem dual_columns (up : Bool) (L : ℝ) (hL : 0<L) (a : ℕ) (ha : a=1 ∨ a=2)
    (y : ℝ) {s : ℝ} (hs : 0<s) (b : Fin 2) :
    RowEq a L s (fun t => columns up L a y t b 0) (fun t => columns up L a y t b 1) := by
  have hR := dual_row (Input3ColumnODE.scale (regular_eq a ha (mul_pos hL hs)) hL hs)
  have hV := dual_row (Input3ColumnODE.scale (decaying_eq a ha (mul_pos hL hs)) hL hs)
  let r := regular a (L*y) b
  let v := decaying a (L*y) b
  have hc := row_scale (row_scale hR r) (qa a L)
  cases up
  · simpa only [columns,Bool.false_eq_true,if_false,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      outer, sourceCovector, regular, decaying, Matrix.cons_val_zero, Matrix.cons_val_one,r] using row_sub (row_scale hV r) hc
  · simpa only [columns,if_true,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,outer,sourceCovector,
      regular,decaying,Matrix.cons_val_zero,Matrix.cons_val_one,r,v] using row_sub (row_scale hR v) hc

theorem source_component (up : Bool) (k : ℕ) (n : Lattice) (hn : n≠0) (a : ℕ) (ha : a=1 ∨ a=2)
    (y : ℝ) {s : ℝ} (hs : 0<s) (u v : Fin 24) :
    let K := fun t => assemble n a (columns up (radius k n) a y t)
    HasDerivAt (fun t => K t u v) (-((K s * generator k n s) u v)) s := by
  intro K
  let B := fun t => columns up (radius k n) a y t
  have h0 := dual_columns up _ (radius_pos k hn) a ha y hs (0:Fin 2)
  have h1 := dual_columns up _ (radius_pos k hn) a ha y hs (1:Fin 2)
  have h := ((((h0.1.ofReal_comp.mul_const (Ec a u v)).add
    (h0.2.ofReal_comp.mul_const ((Ec a * Tn n) u v))).add
    (h1.1.ofReal_comp.mul_const ((Tn n * Ec a) u v))).add
    (h1.2.ofReal_comp.mul_const (Ec (-(a:ℤ)) u v)))
  have he := congrFun (congrFun (right_block k n hn a ha hs
    (B s 0 0) (B s 0 1) (B s 1 0) (B s 1 1)) u) v
  exact h.congr_deriv he.symm

end Input3AllPeriod

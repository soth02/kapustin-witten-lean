import Input3AllPeriodSymbol

open GmOffDiagSym159 Input3SeparatedKernel Input3CorrectedColumns Input3ColumnODE
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

def columns (upper : Bool) (L : ℝ) (a : ℕ) (y s : ℝ) : Block :=
  let half := if upper then outer (decaying a (L*y)) (sourceCovector (regular a (L*s)))
    else outer (regular a (L*y)) (sourceCovector (decaying a (L*s)))
  half - qa a L • outer (regular a (L*y)) (sourceCovector (regular a (L*s)))

theorem column_ode (upper : Bool) {L : ℝ} (hL : 0<L) (a : ℕ) (ha : a=1 ∨ a=2)
    {y : ℝ} (hy : 0<y) (s : ℝ) (b : Fin 2) :
    ColumnEq a L y (fun t => columns upper L a t s 0 b) (fun t => columns upper L a t s 1 b) := by
  have hR := Input3ColumnODE.scale (regular_eq a ha (mul_pos hL hy)) hL hy
  have hV := Input3ColumnODE.scale (decaying_eq a ha (mul_pos hL hy)) hL hy
  let r := sourceCovector (regular a (L*s)) b
  let v := sourceCovector (decaying a (L*s)) b
  have hcorr := mul_const (mul_const hR r) (qa a L)
  cases upper
  · simpa only [columns, Bool.false_eq_true, if_false, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, outer, regular, Matrix.cons_val_zero, Matrix.cons_val_one, r, v,
      mul_comm (qa a L)] using Input3ColumnODE.sub (mul_const hR v) hcorr
  · simpa only [columns, if_true, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, outer, regular,
      decaying, Matrix.cons_val_zero, Matrix.cons_val_one, r, v, mul_comm (qa a L)] using
      Input3ColumnODE.sub (mul_const hV r) hcorr

theorem operator_block (k : ℕ) (n : Lattice) (hn : n≠0) (a : ℕ) (ha : a=1 ∨ a=2)
    (y p q r t : ℝ) (hy : 0<y) :
    generator k n y * blk n a p q r t =
      blk n a (a/y*p+radius k n*r) (a/y*q+radius k n*t) (radius k n*p-a/y*r) (radius k n*q-a/y*t) := by
  rw [generator_mul k n hy, Input3FibreODE.operator_blk n hn a ha _ _ _ _ _ (mul_pos (scale_pos k) hy)]
  ext i j
  simp only [blk,radius,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  push_cast
  have hs : (scale k:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (scale_pos k).ne'
  have ht : (y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hy.ne'
  field_simp [hs,ht]
  ring

def branch (upper : Bool) (k : ℕ) (n : Lattice) (y s : ℝ) : M24 :=
  if n=0 then (if upper then kPlus 0 y s else kMinus 0 y s)
  else assemble n 1 (columns upper (radius k n) 1 y s) + assemble n 2 (columns upper (radius k n) 2 y s)

theorem branch_zero_period (up : Bool) (n : Lattice) (y s : ℝ) :
    branch up 0 n y s = if up then kPlus n y s else kMinus n y s := by
  by_cases hn : n=0
  · subst n; simp [branch]
  · rw [branch,if_neg hn,radius_at_zero]
    change assemble n 1 (branchBlock up n 1 y s) + assemble n 2 (branchBlock up n 2 y s) = _
    cases up <;> simp only [assembled_branch,Bool.false_eq_true,if_false,if_true,kPlus,kMinus,hn]

theorem component_deriv (upper : Bool) (k : ℕ) (n : Lattice) (hn : n≠0) (a : ℕ) (ha : a=1 ∨ a=2)
    {y : ℝ} (hy : 0<y) (s : ℝ) (i j : Fin 24) :
    let M := fun t => assemble n a (columns upper (radius k n) a t s)
    HasDerivAt (fun t => M t i j) ((generator k n y * M y) i j) y := by
  intro M
  let B := fun t => columns upper (radius k n) a t s
  have h0 := column_ode upper (radius_pos k hn) a ha hy s (0 : Fin 2)
  have h1 := column_ode upper (radius_pos k hn) a ha hy s (1 : Fin 2)
  have h := ((((h0.1.ofReal_comp.mul_const (Ec a i j)).add
    (h1.1.ofReal_comp.mul_const ((Ec a * Tn n) i j))).add
    (h0.2.ofReal_comp.mul_const ((Tn n * Ec a) i j))).add
    (h1.2.ofReal_comp.mul_const (Ec (-(a:ℤ)) i j)))
  have he := congrFun (congrFun (operator_block k n hn a ha y
    (B y 0 0) (B y 0 1) (B y 1 0) (B y 1 1) hy) i) j
  exact h.congr_deriv he.symm

theorem branch_deriv (up : Bool) (k : ℕ) (n : Lattice) {y : ℝ} (hy : 0<y) (s : ℝ) (i j : Fin 24) :
    HasDerivAt (fun t => branch up k n t s i j) ((generator k n y * branch up k n y s) i j) y := by
  by_cases hn : n=0
  · subst n
    have hg : ∀ P : M24, generator k 0 y * P = ((y⁻¹:ℝ):ℂ) • mult 4 P 0 y := by
      intro P
      simp only [generator,symbol_scale,Input3VerticalODE.zero_H,smul_zero,add_zero,
        (mult159 P 0 y).2.2.2.2,Matrix.smul_mul]
    cases up
    · simpa only [branch,if_pos rfl,Bool.false_eq_true,if_false,hg,Matrix.smul_apply,smul_eq_mul] using
        Input3VerticalODE.kMinus_zero_deriv hy s i j
    · simpa only [branch,if_pos rfl,if_true,hg,Matrix.smul_apply,smul_eq_mul] using
        Input3VerticalODE.kPlus_zero_deriv hy s i j
  · simpa only [branch,if_neg hn,mul_add,Matrix.add_apply] using
      (component_deriv up k n hn 1 (Or.inl rfl) hy s i j).add
      (component_deriv up k n hn 2 (Or.inr rfl) hy s i j)

end Input3AllPeriod

import Input3ColumnODE
import Input3FibreODE
import Mathlib.Analysis.Complex.RealDeriv

open GmOffDiagSym159 Input3SeparatedKernel Input3CorrectedColumns Input3ColumnODE Input3FibreODE
set_option autoImplicit false
noncomputable section
namespace Input3VerticalODE

theorem branch_deriv (upper : Bool) (n : Lattice) (hn : n ≠ 0) (a : ℕ) (ha : a=1 ∨ a=2)
    {y : ℝ} (hy : 0 < y) (s : ℝ) (k l : Fin 24) :
    let K := fun t => assemble n a (branchBlock upper n a t s)
    HasDerivAt (fun t => K t k l) (((y⁻¹ : ℝ) : ℂ) * mult 4 (K y) n y k l) y := by
  intro K
  let B := fun t => branchBlock upper n a t s
  have hd0 := branch_column upper n hn a ha hy s (0 : Fin 2)
  have hd1 := branch_column upper n hn a ha hy s (1 : Fin 2)
  have h := ((((hd0.1.ofReal_comp.mul_const (Ec a k l)).add
    (hd1.1.ofReal_comp.mul_const ((Ec a * Tn n) k l))).add
    (hd0.2.ofReal_comp.mul_const ((Tn n * Ec a) k l))).add
    (hd1.2.ofReal_comp.mul_const (Ec (-(a:ℤ)) k l)))
  have he := congrFun (congrFun (operator_blk n hn a ha y
    (B y 0 0) (B y 0 1) (B y 1 0) (B y 1 1) hy) k) l
  exact h.congr_deriv he.symm

theorem zero_H : Hn 0 = 0 := by simp [Hn, xi]

theorem kPlus_zero_deriv {y : ℝ} (hy : 0 < y) (s : ℝ) (k l : Fin 24) :
    HasDerivAt (fun t : ℝ => kPlus 0 t s k l)
      (((y⁻¹ : ℝ) : ℂ) * mult 4 (kPlus 0 y s) 0 y k l) y := by
  have e1 : Ac * Ec (-1) = (-1:ℂ) • Ec (-1) := by simpa only [Nat.cast_one] using (Input3Clifford.A_eigen 1 (Or.inl rfl)).2
  have e2 : Ac * Ec (-2) = (-2:ℂ) • Ec (-2) := by simpa only [Nat.cast_ofNat] using (Input3Clifford.A_eigen 2 (Or.inr rfl)).2
  have h := (hasDerivAt_const y s).div (hasDerivAt_id' y) hy.ne'
  have hd := (h.ofReal_comp.mul_const (Ec (-1) k l)).add
    ((h.pow 2).ofReal_comp.mul_const (Ec (-2) k l))
  apply hd.congr_deriv
  rw [(mult159 _ _ _).2.2.2.2, zero_H, smul_zero, add_zero, kPlus_zero, mul_add,
    Matrix.mul_smul, Matrix.mul_smul, e1, e2]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
  ring

theorem kMinus_zero_deriv {y : ℝ} (hy : 0 < y) (s : ℝ) (k l : Fin 24) :
    HasDerivAt (fun t : ℝ => kMinus 0 t s k l)
      (((y⁻¹ : ℝ) : ℂ) * mult 4 (kMinus 0 y s) 0 y k l) y := by
  have e1 : Ac * Ec 1 = (1:ℂ) • Ec 1 := by simpa only [Nat.cast_one] using (Input3Clifford.A_eigen 1 (Or.inl rfl)).1
  have e2 : Ac * Ec 2 = (2:ℂ) • Ec 2 := by simpa only [Nat.cast_ofNat] using (Input3Clifford.A_eigen 2 (Or.inr rfl)).1
  have h := (hasDerivAt_id' y).div_const s
  have hd := ((h.ofReal_comp.mul_const (Ec 1 k l)).add
    ((h.pow 2).ofReal_comp.mul_const (Ec 2 k l))).neg
  apply hd.congr_deriv
  rw [(mult159 _ _ _).2.2.2.2, zero_H, smul_zero, add_zero, kMinus_zero, mul_neg, mul_add,
    Matrix.mul_smul, Matrix.mul_smul, e1, e2]
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  by_cases hs : s=0
  · simp [hs]
  · field_simp [Complex.ofReal_ne_zero.mpr hy.ne', Complex.ofReal_ne_zero.mpr hs]; ring

private theorem mult_add (P Q : M24) (n : Lattice) (y : ℝ) :
    mult 4 (P+Q) n y = mult 4 P n y + mult 4 Q n y := by
  rw [(mult159 _ _ _).2.2.2.2, (mult159 P _ _).2.2.2.2, (mult159 Q _ _).2.2.2.2, mul_add]

theorem kPlus_deriv (n : Lattice) {y : ℝ} (hy : 0 < y) (s : ℝ) (k l : Fin 24) :
    HasDerivAt (fun t : ℝ => kPlus n t s k l)
      (((y⁻¹ : ℝ) : ℂ) * mult 4 (kPlus n y s) n y k l) y := by
  by_cases hn : n=0
  · subst n; exact kPlus_zero_deriv hy s k l
  · have h := (branch_deriv true n hn 1 (Or.inl rfl) hy s k l).add
      (branch_deriv true n hn 2 (Or.inr rfl) hy s k l)
    simpa only [assembled_branch, if_true, kPlus, hn, if_false, mult_add, Matrix.add_apply,
      mul_add] using h

theorem kMinus_deriv (n : Lattice) {y : ℝ} (hy : 0 < y) (s : ℝ) (k l : Fin 24) :
    HasDerivAt (fun t : ℝ => kMinus n t s k l)
      (((y⁻¹ : ℝ) : ℂ) * mult 4 (kMinus n y s) n y k l) y := by
  by_cases hn : n=0
  · subst n; exact kMinus_zero_deriv hy s k l
  · have h := (branch_deriv false n hn 1 (Or.inl rfl) hy s k l).add
      (branch_deriv false n hn 2 (Or.inr rfl) hy s k l)
    simpa only [assembled_branch, Bool.false_eq_true, if_false, kMinus, hn, mult_add,
      Matrix.add_apply, mul_add] using h

theorem coeff_deriv (n : Lattice) {y s : ℝ} (hy : 0 < y) (hne : y ≠ s) (k l : Fin 24) :
    HasDerivAt (fun t : ℝ => coeff 0 t s n k l)
      (((y⁻¹ : ℝ) : ℂ) * coeff 4 y s n k l) y := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [coeff, if_neg (not_le.mpr h)]
    apply (kMinus_deriv n hy s k l).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [coeff, not_le.mpr ht, mult]
  · rw [coeff, if_pos h.le]
    apply (kPlus_deriv n hy s k l).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    simp [coeff, ht.le, mult]

end Input3VerticalODE

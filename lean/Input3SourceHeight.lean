import Input3SourceCovector
import Input3SourceGenerator
import Mathlib.Analysis.Complex.RealDeriv

open GmOffDiagSym159 Input3SeparatedKernel Input3CorrectedColumns Input3ColumnODE
set_option autoImplicit false
noncomputable section

namespace Input3SourceHeight

theorem assembled_deriv (upper : Bool) (n : Lattice) (hn : n ≠ 0) (a : ℕ) (ha : a=1 ∨ a=2)
    (y : ℝ) {s : ℝ} (hs : 0 < s) (k l : Fin 24) :
    let K := fun t => assemble n a (branchBlock upper n a y t)
    HasDerivAt (fun t => K t k l) (-((K s * generator n s) k l)) s := by
  intro K
  let B := fun t => branchBlock upper n a y t
  have hd0 := branch_row upper n hn a ha y hs (0 : Fin 2)
  have hd1 := branch_row upper n hn a ha y hs (1 : Fin 2)
  have h := ((((hd0.1.ofReal_comp.mul_const (Ec a k l)).add
    (hd0.2.ofReal_comp.mul_const ((Ec a * Tn n) k l))).add
    (hd1.1.ofReal_comp.mul_const ((Tn n * Ec a) k l))).add
    (hd1.2.ofReal_comp.mul_const (Ec (-(a:ℤ)) k l)))
  have he := congrFun (congrFun (right_block n hn a ha s
    (B s 0 0) (B s 0 1) (B s 1 0) (B s 1 1)) k) l
  exact h.congr_deriv he.symm

theorem kPlus_deriv (n : Lattice) (hn : n ≠ 0) (y : ℝ) {s : ℝ} (hs : 0 < s) (k l : Fin 24) :
    HasDerivAt (fun t : ℝ => kPlus n y t k l)
      (-((kPlus n y s * generator n s) k l)) s := by
  have h := (assembled_deriv true n hn 1 (Or.inl rfl) y hs k l).add
    (assembled_deriv true n hn 2 (Or.inr rfl) y hs k l)
  simpa only [assembled_branch, if_true, kPlus, hn, if_false, add_mul, Matrix.add_apply,
    neg_add] using h

theorem kMinus_deriv (n : Lattice) (hn : n ≠ 0) (y : ℝ) {s : ℝ} (hs : 0 < s) (k l : Fin 24) :
    HasDerivAt (fun t : ℝ => kMinus n y t k l)
      (-((kMinus n y s * generator n s) k l)) s := by
  have h := (assembled_deriv false n hn 1 (Or.inl rfl) y hs k l).add
    (assembled_deriv false n hn 2 (Or.inr rfl) y hs k l)
  simpa only [assembled_branch, Bool.false_eq_true, if_false, kMinus, hn, add_mul,
    Matrix.add_apply, neg_add] using h

theorem coeff_deriv (n : Lattice) (hn : n ≠ 0) (y : ℝ) {s : ℝ} (hs : 0 < s)
    (hne : y ≠ s) (k l : Fin 24) :
    HasDerivAt (fun t : ℝ => coeff 0 y t n k l)
      (-((coeff 0 y s n * generator n s) k l)) s := by
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [coeff, if_neg (not_le.mpr h), mult, if_pos rfl]
    apply (kMinus_deriv n hn y hs k l).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    simp [not_le.mpr ht]
  · simp only [coeff, if_pos h.le, mult, if_pos rfl]
    apply (kPlus_deriv n hn y hs k l).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [ht.le]

end Input3SourceHeight

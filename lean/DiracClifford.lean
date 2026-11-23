import DiracKernel

noncomputable section
namespace KWDiracKernel
open KWTargetPerturbation KWPrincipalSymbol
open scoped BigOperators

private theorem integer_right_clifford : ∀ i j : Fin 4,
    symbolInt i * (symbolInt j).transpose + symbolInt j * (symbolInt i).transpose =
      if i=j then (2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) else 0 := by
  decide +kernel

/-- The right Clifford relation for the actual, frozen eight-row symbol. -/
theorem right_clifford (i j : Fin 4) :
    symbol i * (symbol j).transpose + symbol j * (symbol i).transpose =
      if i=j then (2 : ℝ) • (1 : KernelMatrix) else 0 := by
  ext r c
  have hz := congrFun (congrFun (integer_right_clifford i j) r) c
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul] at hz ⊢
  simp only [symbol, Matrix.map_apply]
  split_ifs at hz ⊢ <;>
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul] at hz ⊢ <;>
    norm_cast at hz ⊢

def symbolProduct (i j : Fin 4) (r c : Fin 8) : ℝ :=
  ∑ a : Fin 8, symbol i r a * symbol j c a

theorem symbol_product_symmetry (i j : Fin 4) (r c : Fin 8) :
    symbolProduct i j r c + symbolProduct j i r c =
      if i=j then 2*(if r=c then 1 else 0) else 0 := by
  have h := congrFun (congrFun (right_clifford i j) r) c
  by_cases hij : i=j <;>
    simpa [hij,symbolProduct,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.smul_apply,Matrix.one_apply,Matrix.zero_apply,smul_eq_mul] using h

theorem symbol_product_diagonal (i : Fin 4) (r c : Fin 8) :
    symbolProduct i i r c = if r=c then 1 else 0 := by
  have h := symbol_product_symmetry i i r c
  simp only [ite_true] at h
  linarith

/-- The quadratic numerator contraction is radial; all mixed terms cancel. -/
theorem numerator_contraction (x : Point) (r c : Fin 8) :
    (∑ i : Fin 4, x i * ∑ a : Fin 8, symbol i r a * numerator x a c) =
      (∑ i : Fin 4, (x i)^2) * (if r=c then 1 else 0) := by
  have hexpand : (∑ i : Fin 4, x i * ∑ a : Fin 8, symbol i r a * numerator x a c) =
      ∑ i : Fin 4, ∑ j : Fin 4, x i * x j * symbolProduct i j r c := by
    unfold numerator symbolProduct
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hexpand]
  have hsym : (∑ i : Fin 4, ∑ j : Fin 4, x i*x j*symbolProduct j i r c) =
      ∑ i : Fin 4, ∑ j : Fin 4, x i*x j*symbolProduct i j r c := by
    rw [Finset.sum_comm]
    congr 1
    funext i
    congr 1
    funext j
    ring
  have htwice : (∑ i : Fin 4, ∑ j : Fin 4, x i*x j*symbolProduct i j r c) +
      (∑ i : Fin 4, ∑ j : Fin 4, x i*x j*symbolProduct j i r c) =
      2*((∑ i : Fin 4, (x i)^2)*(if r=c then 1 else 0)) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib,← mul_add,symbol_product_symmetry]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    by_cases hrc : r=c
    · simp only [if_pos hrc,mul_one]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · simp [hrc]
  rw [hsym] at htwice
  linarith

end KWDiracKernel

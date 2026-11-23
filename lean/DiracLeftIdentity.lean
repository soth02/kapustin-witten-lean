import DiracKernelIdentity

noncomputable section
namespace KWDiracKernel
open KWTargetPerturbation KWPrincipalSymbol
open KWStaticKWDerivatives (coordDeriv)
open scoped BigOperators

def leftProduct (i j : Fin 4) (r c : Fin 8) : ℝ :=
  ∑ a : Fin 8, symbol i a r * symbol j a c

theorem left_product_symmetry (i j : Fin 4) (r c : Fin 8) :
    leftProduct i j r c + leftProduct j i r c =
      if i=j then 2*(if r=c then 1 else 0) else 0 := by
  have h := congrFun (congrFun (transpose_clifford i j) r) c
  by_cases hij : i=j <;>
    simpa [hij,leftProduct,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.smul_apply,Matrix.one_apply,Matrix.zero_apply,smul_eq_mul] using h

theorem left_product_diagonal (i : Fin 4) (r c : Fin 8) :
    leftProduct i i r c = if r=c then 1 else 0 := by
  have h := left_product_symmetry i i r c
  simp only [ite_true] at h
  linarith

theorem left_numerator_contraction (x : Point) (r c : Fin 8) :
    (∑ i : Fin 4, x i * ∑ a : Fin 8, numerator x r a * symbol i a c) =
      (∑ i : Fin 4, (x i)^2) * (if r=c then 1 else 0) := by
  have hexpand : (∑ i : Fin 4, x i * ∑ a : Fin 8, numerator x r a * symbol i a c) =
      ∑ i : Fin 4, ∑ j : Fin 4, x i * x j * leftProduct j i r c := by
    unfold numerator leftProduct
    simp_rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hexpand]
  have hsym : (∑ i : Fin 4, ∑ j : Fin 4, x i*x j*leftProduct i j r c) =
      ∑ i : Fin 4, ∑ j : Fin 4, x i*x j*leftProduct j i r c := by
    rw [Finset.sum_comm]
    congr 1
    funext i
    congr 1
    funext j
    ring
  have htwice : (∑ i : Fin 4, ∑ j : Fin 4, x i*x j*leftProduct j i r c) +
      (∑ i : Fin 4, ∑ j : Fin 4, x i*x j*leftProduct i j r c) =
      2*((∑ i : Fin 4, (x i)^2)*(if r=c then 1 else 0)) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib,← mul_add,left_product_symmetry]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    by_cases hrc : r=c
    · simp only [if_pos hrc,mul_one]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · simp [hrc]
  rw [hsym] at htwice
  linarith

def leftDiracKernel (epsilon : ℝ) (x : Point) : KernelMatrix :=
  fun r c => ∑ i : Fin 4, ∑ a : Fin 8,
    coordDeriv (fun z => kernel epsilon z r a) x i * symbol i a c

theorem left_kernel_derivative_contraction (q : ℝ) (x : Point) (r c : Fin 8) :
    (∑ i : Fin 4, ∑ a : Fin 8,
      (symbol i a r/q^2-4*x i*numerator x r a/q^3)*symbol i a c) =
      (4/q^2-4*(∑ i : Fin 4,(x i)^2)/q^3)*(if r=c then 1 else 0) := by
  have hterm (i : Fin 4) :
      (∑ a : Fin 8, (symbol i a r/q^2-4*x i*numerator x r a/q^3)*symbol i a c) =
      leftProduct i i r c/q^2 -
        4*(x i*∑ a : Fin 8,numerator x r a*symbol i a c)/q^3 := by
    simp only [sub_mul,div_mul_eq_mul_div,Finset.sum_sub_distrib,← Finset.sum_div]
    change leftProduct i i r c / q^2 - _ = _
    congr 1
    congr 1
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [hterm,left_product_diagonal]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [← Finset.sum_div,← Finset.mul_sum]
  rw [left_numerator_contraction]
  ring

/-- The left differential identity needed to reconstruct a compact field
from its actual eight-row derivative. -/
theorem left_dirac_kernel_identity (epsilon : ℝ) (x : Point)
    (hq : denominator epsilon x ≠ 0) :
    leftDiracKernel epsilon x =
      (4*epsilon^2/(denominator epsilon x)^3) • (1 : KernelMatrix) := by
  ext r c
  simp only [leftDiracKernel,kernel_partial epsilon x hq]
  rw [left_kernel_derivative_contraction]
  simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  congr 1
  have hv : denominator epsilon x = epsilon^2+∑i:Fin 4,(x i)^2 := rfl
  field_simp [hq]
  rw [hv]
  ring

end KWDiracKernel

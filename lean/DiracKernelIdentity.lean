import DiracClifford

noncomputable section
namespace KWDiracKernel
open KWTargetPerturbation KWPrincipalSymbol
open KWStaticKWDerivatives (coordDeriv)
open scoped BigOperators

/-- Rational contraction with a genuinely independent scalar denominator.
This keeps normalization from expanding all eight matrix entries at once. -/
theorem kernel_derivative_contraction (q : ℝ) (x : Point) (r c : Fin 8) :
    (∑ i : Fin 4, ∑ a : Fin 8, symbol i r a *
      (symbol i c a/q^2-4*x i*numerator x a c/q^3)) =
      (4/q^2-4*(∑ i : Fin 4,(x i)^2)/q^3)*(if r=c then 1 else 0) := by
  have hterm (i : Fin 4) :
      (∑ a : Fin 8, symbol i r a *
        (symbol i c a/q^2-4*x i*numerator x a c/q^3)) =
      symbolProduct i i r c/q^2 -
        4*(x i*∑ a : Fin 8,symbol i r a*numerator x a c)/q^3 := by
    simp only [mul_sub,← mul_div_assoc,Finset.sum_sub_distrib,← Finset.sum_div]
    change symbolProduct i i r c / q^2 - _ = _
    congr 1
    congr 1
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [hterm,symbol_product_diagonal]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [← Finset.sum_div,← Finset.mul_sum]
  rw [numerator_contraction]
  ring

/-- The actual canonical derivative is a positive radial scalar matrix.
No integral representation or Hölder estimate is asserted here. -/
theorem dirac_kernel_identity (epsilon : ℝ) (x : Point)
    (hq : denominator epsilon x ≠ 0) :
    diracKernel epsilon x =
      (4*epsilon^2/(denominator epsilon x)^3) • (1 : KernelMatrix) := by
  ext r c
  simp only [diracKernel,kernel_partial epsilon x hq]
  rw [kernel_derivative_contraction]
  simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  congr 1
  have hv : denominator epsilon x = epsilon^2+∑i:Fin 4,(x i)^2 := rfl
  field_simp [hq]
  rw [hv]
  ring

theorem regularized_dirac_kernel_identity (epsilon : ℝ) (he : epsilon ≠ 0)
    (x : Point) :
    diracKernel epsilon x =
      (4*epsilon^2/(denominator epsilon x)^3) • (1 : KernelMatrix) :=
  dirac_kernel_identity epsilon x (denominator_pos epsilon he x).ne'

theorem dirac_kernel_away_from_zero (x : Point) (hq : denominator 0 x ≠ 0) :
    diracKernel 0 x = 0 := by
  rw [dirac_kernel_identity 0 x hq]
  simp

end KWDiracKernel

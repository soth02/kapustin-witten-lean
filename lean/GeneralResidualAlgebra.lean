import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Conditional finite-index jet algebra for the polarized residual.
All derivatives are supplied as real arrays with explicit identities; this
module does not identify them with derivatives of a physical amplitude. -/
noncomputable section
open scoped BigOperators
namespace KWGeneralResidualAlgebra
variable {ι : Type*} [Fintype ι]

/-- Symmetry reduces the ordered squared-radius-difference sum to row contractions. -/
theorem symmetric_square_sum (R : ι → ℝ) (A : ι → ι → ℝ)
    (hR : ∀ i, R i ≠ 0) (hA : ∀ i j, A i j = A j i) :
    (1/2 : ℝ) * (∑ i, ∑ j, A i j * (R i-R j)^2 / (R i*R j)) =
      (∑ i, (∑ j, R j * A i j) / R i) - ∑ i, ∑ j, A i j := by
  have heq : ∀ i j, A i j * (R i-R j)^2 / (R i*R j) =
      R j*A i j/R i + R i*A i j/R j - 2*A i j := by
    intro i j
    field_simp [hR i, hR j]
    ring
  have hswap : (∑ i, ∑ j, R i*A i j/R j) = ∑ i, ∑ j, R j*A i j/R i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i]
  simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hswap]
  simp_rw [← Finset.mul_sum, ← Finset.sum_div]
  ring

/-- Euler identities and the endpoint wave identity imply the pair-difference reduction. -/
theorem euler_pair_identity (R u v : ι → ℝ) (H : ι → ι → ℝ)
    (f fy fyy y n : ℝ) (hR : ∀ i, R i ≠ 0)
    (hH : ∀ i j, H i j = H j i)
    (he : (∑ i, R i*u i) + y*fy = (n+1)*f)
    (hed : ∀ i, (∑ j, R j*H i j) + y*v i = n*u i)
    (hwave : fyy = ∑ i, ∑ j, H i j) :
    (1/2 : ℝ) * (∑ i, ∑ j, (f*H i j-u i*u j)*(R i-R j)^2/(R i*R j)) =
      -f*fyy + (∑ i, u i)^2 -
        ∑ i, (y*f*v i+f*u i-y*fy*u i)/R i := by
  have hs := symmetric_square_sum R (fun i j => f*H i j-u i*u j) hR
    (fun i j => by dsimp only; rw [hH i j]; ring)
  have hrow : ∀ i, (∑ j, R j*(f*H i j-u i*u j)) =
      -(y*f*v i+f*u i-y*fy*u i) := by
    intro i
    have hr : (∑ j, R j*(f*H i j-u i*u j)) =
        f*(∑ j, R j*H i j)-u i*(∑ j, R j*u j) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hr]
    rw [show (∑ j, R j*H i j) = n*u i-y*v i by linarith [hed i],
      show (∑ j, R j*u j) = (n+1)*f-y*fy by linarith [he]]
    ring
  have htotal : (∑ i, ∑ j, (f*H i j-u i*u j)) = f*fyy-(∑ i, u i)^2 := by
    rw [hwave, pow_two, Fintype.sum_mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hs]
  simp_rw [hrow, neg_div, Finset.sum_neg_distrib]
  rw [htotal]
  ring

/-- The full formal chain-rule expression, prior to any jet simplification. -/
def chainResidual (R u v : ι → ℝ) (H G : ι → ι → ℝ)
    (f fy fyy y Q : ℝ) : ℝ :=
  f * (fyy + 2*(∑ i, u i/R i) + 2*y*(∑ i, v i/R i) +
      ∑ i, ∑ j, H i j*G i j) -
    (fy^2 + 2*y*fy*(∑ i, u i/R i) + ∑ i, ∑ j, u i*u j*G i j) + Q

/-- Expand the formal Laplacian and gradient expressions into determinant coefficients. -/
theorem chainResidual_expansion (R u v : ι → ℝ) (H G : ι → ι → ℝ)
    (f fy fyy y Q : ℝ) :
    chainResidual R u v H G f fy fyy y Q = f*fyy-fy^2+Q +
      2*(∑ i, (y*f*v i+f*u i-y*fy*u i)/R i) +
      ∑ i, ∑ j, (f*H i j-u i*u j)*G i j := by
  have hN : (∑ i, (y*f*v i+f*u i-y*fy*u i)/R i) =
      y*f*(∑ i, v i/R i)+f*(∑ i, u i/R i)-y*fy*(∑ i, u i/R i) := by
    simp_rw [sub_div, add_div, mul_div_assoc, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA : (∑ i, ∑ j, (f*H i j-u i*u j)*G i j) =
      f*(∑ i, ∑ j, H i j*G i j)-(∑ i, ∑ j, u i*u j*G i j) := by
    simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hN,hA]
  unfold chainResidual
  ring

/-- Algebraic insertion of the distance-dependent dot-product correction. -/
theorem dot_correction (R : ι → ℝ) (A G d : ι → ι → ℝ)
    (hR : ∀ i, R i ≠ 0)
    (hG : ∀ i j, G i j = 1+((R i-R j)^2-d i j)/(2*R i*R j)) :
    (∑ i, ∑ j, A i j*G i j) = (∑ i, ∑ j, A i j) +
      (1/2 : ℝ)*(∑ i, ∑ j, A i j*(R i-R j)^2/(R i*R j)) -
      (1/2 : ℝ)*(∑ i, ∑ j, A i j*d i j/(R i*R j)) := by
  have heq : ∀ i j, A i j*G i j = A i j +
      (1/2 : ℝ)*(A i j*(R i-R j)^2/(R i*R j)) -
      (1/2 : ℝ)*(A i j*d i j/(R i*R j)) := by
    intro i j
    rw [hG i j]
    field_simp [hR i, hR j]
    ring
  simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- General finite-index residual reduction from explicit independent jet identities.
The conclusion is an ordered pair sum with factor one half. No spatial derivative
identification, integral formula, or positivity of pair coefficients is assumed or proved here. -/
theorem general_residual_identity (R u v : ι → ℝ) (H G d : ι → ι → ℝ)
    (f fy fyy y n Q : ℝ) (hR : ∀ i, R i ≠ 0)
    (hH : ∀ i j, H i j = H j i)
    (he : (∑ i, R i*u i) + y*fy = (n+1)*f)
    (hed : ∀ i, (∑ j, R j*H i j) + y*v i = n*u i)
    (hwave : fyy = ∑ i, ∑ j, H i j)
    (hendpoint : fy^2-(∑ i, u i)^2 = Q)
    (hG : ∀ i j, G i j = 1+((R i-R j)^2-d i j)/(2*R i*R j)) :
    chainResidual R u v H G f fy fyy y Q =
      -(1/2 : ℝ)*(∑ i, ∑ j,
        (f*H i j-u i*u j)*((R i-R j)^2+d i j)/(R i*R j)) := by
  have hT := euler_pair_identity R u v H f fy fyy y n hR hH he hed hwave
  have htotal : (∑ i, ∑ j, (f*H i j-u i*u j)) = f*fyy-(∑ i, u i)^2 := by
    rw [hwave, pow_two, Fintype.sum_mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [chainResidual_expansion,
    dot_correction R (fun i j => f*H i j-u i*u j) G d hR hG, htotal]
  simp_rw [mul_add, add_div, Finset.sum_add_distrib]
  nlinarith [hT, hendpoint]

#print axioms symmetric_square_sum
#print axioms euler_pair_identity
#print axioms chainResidual_expansion
#print axioms dot_correction
#print axioms general_residual_identity
end KWGeneralResidualAlgebra


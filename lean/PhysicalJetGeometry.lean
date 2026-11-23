import RadiusGeometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Actual physical radius jets indexed by list positions. Repeated centers are
allowed. The planar potential is represented as a real product of squared distances. -/
noncomputable section
open scoped BigOperators
namespace KWPhysicalJetGeometry
open KWGeometryBounds

def R (centers : List (ℝ × ℝ)) (x w y : ℝ) (i : Fin centers.length) : ℝ :=
  radius x w y centers[i.val].1 centers[i.val].2

def dX (centers : List (ℝ × ℝ)) (x w y : ℝ) (i : Fin centers.length) : ℝ :=
  deriv (fun t => R centers t w y i) x

def dW (centers : List (ℝ × ℝ)) (x w y : ℝ) (i : Fin centers.length) : ℝ :=
  deriv (fun t => R centers x t y i) w

def dY (centers : List (ℝ × ℝ)) (x w y : ℝ) (i : Fin centers.length) : ℝ :=
  deriv (fun t => R centers x w t i) y

def dXX (centers : List (ℝ × ℝ)) (x w y : ℝ) (i : Fin centers.length) : ℝ :=
  deriv (deriv (fun t => R centers t w y i)) x

def dWW (centers : List (ℝ × ℝ)) (x w y : ℝ) (i : Fin centers.length) : ℝ :=
  deriv (deriv (fun t => R centers x t y i)) w

def dYY (centers : List (ℝ × ℝ)) (x w y : ℝ) (i : Fin centers.length) : ℝ :=
  deriv (deriv (fun t => R centers x w t i)) y

def G (centers : List (ℝ × ℝ)) (x w y : ℝ) (i j : Fin centers.length) : ℝ :=
  dX centers x w y i*dX centers x w y j +
    dW centers x w y i*dW centers x w y j + dY centers x w y i*dY centers x w y j

def separation (centers : List (ℝ × ℝ)) (i j : Fin centers.length) : ℝ :=
  (centers[i.val].1-centers[j.val].1)^2 + (centers[i.val].2-centers[j.val].2)^2

def planarPotential (centers : List (ℝ × ℝ)) (x w : ℝ) : ℝ :=
  ∏ i : Fin centers.length, ((x-centers[i.val].1)^2+(w-centers[i.val].2)^2)

theorem R_positive (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y)
    (i : Fin centers.length) : 0 < R centers x w y i := radius_pos _ _ _ _ _ hy

theorem dX_eq (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y)
    (i : Fin centers.length) : dX centers x w y i = (x-centers[i.val].1)/R centers x w y i :=
  KWRadiusDerivatives.deriv_x _ _ _ _ _ hy

theorem dW_eq (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y)
    (i : Fin centers.length) : dW centers x w y i = (w-centers[i.val].2)/R centers x w y i :=
  KWRadiusDerivatives.deriv_w _ _ _ _ _ hy

theorem dY_eq (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y)
    (i : Fin centers.length) : dY centers x w y i = y/R centers x w y i :=
  KWRadiusDerivatives.deriv_y _ _ _ _ _ hy

theorem radius_laplacian (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y)
    (i : Fin centers.length) :
    dXX centers x w y i+dWW centers x w y i+dYY centers x w y i = 2/R centers x w y i :=
  KWRadiusDerivatives.laplacian_radius _ _ _ _ _ hy

theorem dot_geometry (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y)
    (i j : Fin centers.length) :
    G centers x w y i j = 1+((R centers x w y i-R centers x w y j)^2-separation centers i j)/
      (2*R centers x w y i*R centers x w y j) := by
  have h := KWRadiusGeometry.pair_gradient_dot x w y centers[i.val].1 centers[i.val].2
    centers[j.val].1 centers[j.val].2 hy
  change G centers x w y i j =
    ((R centers x w y i)^2+(R centers x w y j)^2-separation centers i j)/
      (2*R centers x w y i*R centers x w y j) at h
  rw [h]
  have hi := ne_of_gt (R_positive centers x w y hy i)
  have hj := ne_of_gt (R_positive centers x w y hy j)
  field_simp [hi,hj]
  ring

theorem separation_self (centers : List (ℝ × ℝ)) (i : Fin centers.length) :
    separation centers i i = 0 := by simp [separation]

theorem endpoint_product (centers : List (ℝ × ℝ)) (x w y : ℝ) :
    (∏ i : Fin centers.length, ((R centers x w y i)^2-y^2)) = planarPotential centers x w := by
  unfold planarPotential
  apply Finset.prod_congr rfl
  intro i _
  simp only [R, radius_sq]
  ring

/-- Universal finite weighted gradient-square expansion before geometric substitution. -/
theorem weighted_square_sum {ι : Type*} [Fintype ι] (a b c u : ι → ℝ) (fy : ℝ) :
    (∑ i, a i*u i)^2+(∑ i, b i*u i)^2+((∑ i, c i*u i)+fy)^2 =
      fy^2+2*fy*(∑ i, c i*u i)+
      ∑ i, ∑ j, u i*u j*(a i*a j+b i*b j+c i*c j) := by
  have hs : (∑ i, a i*u i)^2+(∑ i, b i*u i)^2+(∑ i, c i*u i)^2 =
      ∑ i, ∑ j, u i*u j*(a i*a j+b i*b j+c i*c j) := by
    simp_rw [pow_two, Fintype.sum_mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  nlinarith [hs]

/-- Geometry applied to arbitrary independent radius coefficients and a height coefficient. -/
theorem physical_gradient_square (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y)
    (u : Fin centers.length → ℝ) (fy : ℝ) :
    (∑ i, dX centers x w y i*u i)^2+(∑ i, dW centers x w y i*u i)^2+
      ((∑ i, dY centers x w y i*u i)+fy)^2 =
      fy^2+2*y*fy*(∑ i, u i/R centers x w y i)+
      ∑ i, ∑ j, u i*u j*G centers x w y i j := by
  rw [weighted_square_sum]
  change fy^2+2*fy*(∑ i, dY centers x w y i*u i)+
    (∑ i, ∑ j, u i*u j*G centers x w y i j) = _
  have hs : (∑ i, dY centers x w y i*u i) = y*(∑ i, u i/R centers x w y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [dY_eq centers x w y hy i]
    ring
  rw [hs]
  ring

#print axioms R_positive
#print axioms dX_eq
#print axioms dW_eq
#print axioms dY_eq
#print axioms radius_laplacian
#print axioms dot_geometry
#print axioms separation_self
#print axioms endpoint_product
#print axioms weighted_square_sum
#print axioms physical_gradient_square
end KWPhysicalJetGeometry

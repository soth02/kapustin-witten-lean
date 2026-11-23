import CPhysSignedPotentialDifference155
import CPhysOutputHermitianSymmetries134
import CPhysOutputYV0Algebra152

set_option autoImplicit false
open scoped Matrix
namespace CPhysSignedPotentialDifference155Application
open KWCPhys363 CPhysOutputHermitianSymmetries134
theorem literal_signed_potential_difference
    (n : ℤ) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let Z : ℤ → ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun m u =>
      lift (R u) + (Complex.I * (m : ℂ)) • lift (B u)
    let K : ℤ → ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun m u =>
      (s u : ℂ) • (lift X * Z m u)
    let Kp : ℤ → Matrix (Fin 24) (Fin 24) ℂ := fun m i j =>
      deriv (fun u : ℝ => K m u i j) h
    let Fn : ℤ → Matrix (Fin 24) (Fin 24) ℂ := fun m =>
      lift (F h) + (Complex.I * (m : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ)
    ((Z n h).conjTranspose * Z n h - Kp n) -
      ((Z 0 h).conjTranspose * Z 0 h - Kp 0) =
      -((p h)⁻¹ : ℂ) • (Fn n * Fn n - Fn 0 * Fn 0) := by
  exact CPhysSignedPotentialDifference155.literal_signed_potential_difference n h hh0 hh1
end CPhysSignedPotentialDifference155Application

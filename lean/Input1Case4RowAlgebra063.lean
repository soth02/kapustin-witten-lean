import Input1DiskSquareTransfer1579
set_option autoImplicit false
set_option maxHeartbeats 4000000
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1Case4RowAlgebra063

theorem case4_row_algebra (q : Space) (v : V) (d : Fin 3 → V) :
    (∑ j : Fin 3, (((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
      ((((d 2 + gamma1 (d 0) + gamma2 (d 1) + rho1 (diagonalAd (modelHiggs q 0) v) +
          rho2 (diagonalAd (modelHiggs q 1) v) + rho3 (diagonalAd (modelHiggs q 2) v))
          ((4 : Fin 8), j) : ℝ) : ℂ) -
        Complex.I * (((d 2 + gamma1 (d 0) + gamma2 (d 1) + rho1 (diagonalAd (modelHiggs q 0) v) +
          rho2 (diagonalAd (modelHiggs q 1) v) + rho3 (diagonalAd (modelHiggs q 2) v))
          ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) =
    (∑ j : Fin 3, (((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
      (((d 2 ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((d 2 ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) +
    2 * ((modelHiggs q 2 2 : ℝ) : ℂ) *
      (∑ j : Fin 3, (((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
        (((v ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((v ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) +
    (∑ j : Fin 3, (((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
      (-((d 0 ((7 : Fin 8), j) : ℝ) : ℂ) - ((d 1 ((2 : Fin 8), j) : ℝ) : ℂ) -
        Complex.I * ((d 0 ((2 : Fin 8), j) : ℝ) : ℂ) +
        Complex.I * ((d 1 ((7 : Fin 8), j) : ℝ) : ℂ)) / 2) := by
  simp [Fin.sum_univ_three, gamma1, gamma2, rho1, rho2, rho3,
    diagonalAd, taubesBracket, modelHiggs, sigma, EuclideanSpace.single_apply]
  apply Complex.ext <;> simp <;> ring

end Input1Case4RowAlgebra063

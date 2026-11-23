import RadialDefinitions718
import Input1Case4RowAlgebra063
import Input1Case4PairDeriv063
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1Case4Row063

theorem case4_row_identity (psi : Space → V) (q : Space) (hq : 0 < q 2)
    (hpsi : DifferentiableAt ℝ psi q) :
    fderiv ℝ (fun x : Space => ∑ j : Fin 3,
        (((modelHiggs x 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs x 1 j : ℝ) : ℂ)) *
        (((psi x ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi x ((5 : Fin 8), j) : ℝ) : ℂ)) / 2)
      q (sigma 2) =
    (∑ j : Fin 3, (((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
      (((Xi2 psi q ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((Xi2 psi q ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) +
    (∑ j : Fin 3, (((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
      (((nablaCartesian psi q 0 ((7 : Fin 8), j) : ℝ) : ℂ) +
        ((nablaCartesian psi q 1 ((2 : Fin 8), j) : ℝ) : ℂ) +
        Complex.I * ((nablaCartesian psi q 0 ((2 : Fin 8), j) : ℝ) : ℂ) -
        Complex.I * ((nablaCartesian psi q 1 ((7 : Fin 8), j) : ℝ) : ℂ)) / 2) := by
  have hn : nablaCartesian psi q 2 = fderiv ℝ psi q (sigma 2) := by
    have hz : diagonalAd 0 (psi q) = 0 := by
      ext ⟨r,j⟩; fin_cases j <;> simp [diagonalAd, taubesBracket]
    simp [nablaCartesian, modelConnection, hz]
  have ha := Input1Case4RowAlgebra063.case4_row_algebra q (psi q)
    (nablaCartesian psi q)
  change (∑ j : Fin 3, _ * (((Xi2 psi q ((4 : Fin 8), j) : ℝ) : ℂ) -
      Complex.I * ((Xi2 psi q ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) = _ at ha
  rw [hn] at ha
  rw [Input1Case4PairDeriv063.case4_pairing_tderiv psi q hq hpsi]
  have hc : (∑ j : Fin 3,
      (((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
      (-((nablaCartesian psi q 0 ((7 : Fin 8), j) : ℝ) : ℂ) -
        ((nablaCartesian psi q 1 ((2 : Fin 8), j) : ℝ) : ℂ) -
        Complex.I * ((nablaCartesian psi q 0 ((2 : Fin 8), j) : ℝ) : ℂ) +
        Complex.I * ((nablaCartesian psi q 1 ((7 : Fin 8), j) : ℝ) : ℂ)) / 2) =
      -(∑ j : Fin 3,
      (((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
      (((nablaCartesian psi q 0 ((7 : Fin 8), j) : ℝ) : ℂ) +
        ((nablaCartesian psi q 1 ((2 : Fin 8), j) : ℝ) : ℂ) +
        Complex.I * ((nablaCartesian psi q 0 ((2 : Fin 8), j) : ℝ) : ℂ) -
        Complex.I * ((nablaCartesian psi q 1 ((7 : Fin 8), j) : ℝ) : ℂ)) / 2) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hc] at ha
  rw [ha]
  ring


end Input1Case4Row063

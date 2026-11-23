import Input1StepADecouple066
import Input1StepAProjectedEquation
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepAProjection
open scoped ContDiff
namespace Input1StepAProjectedDecoupling

/-- The complete projected equation on the actual open upper half-space. -/
theorem projected_equation_on_cone (psi : Space → V)
    (hsmooth : ContDiffOn ℝ ∞ psi {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 psi x = 0) (q : Space) (hq : 0 < q 2) :
    (∑ u : Fin 3, nablaCartesian (fun x => nablaCartesian (fun y => P27 (psi y)) x u) q u) =
      -(∑ k : Fin 3, diagonalAd (modelHiggs q k) (diagonalAd (modelHiggs q k) (P27 (psi q)))) :=
  projected_equation_of_rows psi hsmooth q hq
    (Input1StepADecouple066.slot_decoupling_on_cone psi hsmooth hXi q hq)

end Input1StepAProjectedDecoupling
#print axioms Input1StepAProjectedDecoupling.projected_equation_on_cone

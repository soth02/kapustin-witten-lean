import Input1Case4Row063
import Input1Case4SlotKill064
import Input1Case4PairHomog064
import Input1ConeTIndependence062
import Input1ConeVanish062
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1Case4Join064

theorem case4_pairing_zero (lambda : ℝ) (hlam : 0 < 1 + lambda) (psi : Space → V)
    (hdiff : ∀ x : Space, 0 < x 2 → DifferentiableAt ℝ psi x)
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 psi x = 0)
    (hslot : ∀ x : Space, 0 < x 2 → ∀ j : Fin 3,
      psi x ((2 : Fin 8), j) = 0 ∧ psi x ((7 : Fin 8), j) = 0)
    (hhom : ∀ c : ℝ, 0 < c → ∀ x : Space, 0 < x 2 → psi (c • x) = c ^ (-lambda) • psi x) :
    ∀ x : Space, 0 < x 2 →
      (∑ j : Fin 3, (((modelHiggs x 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs x 1 j : ℝ) : ℂ)) *
        (((psi x ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi x ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) = 0 := by
  let h (x : Space) := ∑ j : Fin 3,
    (((modelHiggs x 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs x 1 j : ℝ) : ℂ)) *
    (((psi x ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((psi x ((5 : Fin 8), j) : ℝ) : ℂ)) / 2
  have dh (x : Space) (hx : 0 < x 2) : DifferentiableAt ℝ h x :=
    Input1Case4PairHomog064.pairing_differentiableAt psi x hx (hdiff x hx)
  have dt (x : Space) (hx : 0 < x 2) : fderiv ℝ h x (sigma 2) = 0 := by
    have hood : ∀ᶠ y : Space in nhds x, 0 < y 2 :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous).mem_nhds hx
    have z := Input1Case4SlotKill064.correction_zero psi x (hdiff x hx)
      (hood.mono (fun y hy => hslot y hy))
    unfold h
    rw [Input1Case4Row063.case4_row_identity psi x hx (hdiff x hx), z, hXi x hx]
    simp
  have north_pos : 0 < northVec 2 := by simp [northVec]
  exact Input1ConeVanish062.cone_vanish (1+lambda) hlam h (dh northVec north_pos).continuousAt
    (Input1ConeTIndependence062.t_independent h dh dt)
    (fun c hc x hx => Input1Case4PairHomog064.pairing_smul lambda psi c hc x (hhom c hc x hx))

end Input1Case4Join064
#print axioms Input1Case4Join064.case4_pairing_zero

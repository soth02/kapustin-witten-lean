import RadialDefinitions718
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1StepASlot2066

theorem slot2_weitzenbock (v : V) (D : Fin 3 → V) (DD : Fin 3 → Fin 3 → V)
    (h : Fin 3 → Space) (Dh : Fin 3 → Fin 3 → Space) (F : Fin 3 → Fin 3 → Space)
    (hcurv : ∀ w u : Fin 3, DD w u - DD u w = diagonalAd (F w u) v)
    (hC0 : Dh 2 1 = taubesBracket (h 0) (h 2))
    (hC1 : Dh 2 0 = -taubesBracket (h 1) (h 2))
    (hC3 : Dh 0 1 = Dh 1 0)
    (hC6 : Dh 1 1 = -Dh 0 0)
    (hC4 : Dh 0 2 = F 1 2)
    (hC5 : Dh 1 2 = F 2 0)
    (hC7 : Dh 2 2 = taubesBracket (h 1) (h 0) + F 0 1)
    (Y : V)
    (hY : Y = D 2 + gamma1 (D 0) + gamma2 (D 1) + rho1 (diagonalAd (h 0) v) +
      rho2 (diagonalAd (h 1) v) + rho3 (diagonalAd (h 2) v))
    (NY : Fin 3 → V)
    (hNY : ∀ w : Fin 3, NY w = DD w 2 + gamma1 (DD w 0) + gamma2 (DD w 1) +
      rho1 (diagonalAd (Dh w 0) v + diagonalAd (h 0) (D w)) +
      rho2 (diagonalAd (Dh w 1) v + diagonalAd (h 1) (D w)) +
      rho3 (diagonalAd (Dh w 2) v + diagonalAd (h 2) (D w)))
    (j : Fin 3) :
    -NY 2 ((2 : Fin 8), j) + NY 1 ((4 : Fin 8), j) - NY 0 ((5 : Fin 8), j) +
      diagonalAd (h 1) Y ((0 : Fin 8), j) - diagonalAd (h 0) Y ((1 : Fin 8), j) +
      diagonalAd (h 2) Y ((7 : Fin 8), j) =
    -(DD 0 0 + DD 1 1 + DD 2 2) ((2 : Fin 8), j) -
      (diagonalAd (h 0) (diagonalAd (h 0) v) + diagonalAd (h 1) (diagonalAd (h 1) v) +
        diagonalAd (h 2) (diagonalAd (h 2) v)) ((2 : Fin 8), j) := by
  subst Y
  rw [hNY 2, hNY 1, hNY 0]
  rw [hC0, hC1, hC3, hC6, hC4, hC5, hC7]
  have c20 := congrArg (fun z : V => z ((5 : Fin 8), j)) (hcurv 2 0)
  have c12 := congrArg (fun z : V => z ((4 : Fin 8), j)) (hcurv 1 2)
  have c01 := congrArg (fun z : V => z ((7 : Fin 8), j)) (hcurv 0 1)
  clear hcurv hNY hC0 hC1 hC3 hC6 hC4 hC5 hC7
  fin_cases j <;>
    simp [gamma1, gamma2, rho1, rho2, rho3, diagonalAd, taubesBracket] at c20 c12 c01 ⊢ <;>
    linear_combination c20 + c12 + c01


end Input1StepASlot2066

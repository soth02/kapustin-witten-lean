import Input2AngularFullActionLinearity336

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946

namespace Input2ComplexPotDecomp458


open KWStaticKWAlgebra KWA3TransverseSymmetry KWPairPrincipal314
open Input2ChargeOnePotentialClifford269

theorem real_param_decomposition (a b g2 h p q : ℝ) (w : Fin 8 → Vec) :
    reconstructedPotential ![a,b,g2] h p q w =
      a • reconstructedPotential ![1,0,0] 0 0 0 w +
      b • reconstructedPotential ![0,1,0] 0 0 0 w +
      g2 • reconstructedPotential ![0,0,1] 0 0 0 w +
      (h*p) • reconstructedPotential ![0,0,0] 1 1 0 w +
      (h*q) • reconstructedPotential ![0,0,0] 1 0 1 w := by
  funext r k
  fin_cases r <;> fin_cases k <;>
    simp [pot_closed_row0, pot_closed_row1, pot_closed_row2, pot_closed_row3,
      pot_closed_row4, pot_closed_row5, pot_closed_row6, pot_closed_row7] <;> ring

theorem complexify_real_smul (t : ℝ) (u v : Fin 8 → Vec) :
    complexify (t • u) (t • v) = (t : ℂ) • complexify u v := by
  simpa using Input2AngularFullActionLinearity336.complexify_smul (t : ℂ) u v

theorem complexPot_param_decomposition (n : Fin 3 → ℝ) (g2 h p q : ℝ) (z : CValue) :
    Input2ChargeOnePotentialClifford269.complexPot n g2 h p q z =
      ((n 0 : ℝ) : ℂ) • Input2ChargeOnePotentialClifford269.complexPot
          (![1, 0, 0] : Fin 3 → ℝ) 0 0 0 0 z +
        ((n 1 : ℝ) : ℂ) • Input2ChargeOnePotentialClifford269.complexPot
          (![0, 1, 0] : Fin 3 → ℝ) 0 0 0 0 z +
        ((g2 : ℝ) : ℂ) • Input2ChargeOnePotentialClifford269.complexPot
          (![0, 0, 0] : Fin 3 → ℝ) 1 0 0 0 z +
        ((h * p : ℝ) : ℂ) • Input2ChargeOnePotentialClifford269.complexPot
          (![0, 0, 0] : Fin 3 → ℝ) 0 1 1 0 z +
        ((h * q : ℝ) : ℂ) • Input2ChargeOnePotentialClifford269.complexPot
          (![0, 0, 0] : Fin 3 → ℝ) 0 1 0 1 z := by
  unfold Input2ChargeOnePotentialClifford269.complexPot
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [real_param_decomposition (n 0) (n 1) g2 h p q (reSlots z),
    real_param_decomposition (n 0) (n 1) g2 h p q (imSlots z)]
  simp only [← model_complexify_add, complexify_real_smul]


end Input2ComplexPotDecomp458

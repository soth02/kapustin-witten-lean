import Input3SeparatedKernel

open Input3SeparatedKernel
open scoped Matrix
set_option autoImplicit false
noncomputable section
namespace Input3FiniteSourceAction

def modeTerm (i : Fin 5) (n : Lattice) (y : ℝ) (g : ℝ → Fin 24 → ℂ) (k : Fin 24) (s : ℝ) :=
  ((s⁻¹:ℝ):ℂ) * (coeff i y s n *ᵥ g s) k

end Input3FiniteSourceAction

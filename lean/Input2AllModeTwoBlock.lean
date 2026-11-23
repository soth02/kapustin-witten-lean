import Input2B2Gap581
import Input2B2Potential575

set_option autoImplicit false
noncomputable section
open MeasureTheory Input2B2Shifted581
open scoped ContDiff
namespace Input2ConeComparison

abbrev Two := EuclideanSpace ℂ (Fin 2)
def rho (b : ℝ) := Real.sqrt (1-b^2)
def twoPrincipal (b : ℝ) : Two →L[ℝ] Two := mat 0 (-rho b) (rho b) 0
def twoPotential (k : ℤ) (b : ℝ) : Two →L[ℝ] Two :=
  mat (-(k:ℝ)-1) (((k:ℝ)+3)*b/rho b+rho b/b)
    (((k:ℝ)+2)*b/rho b+rho b/b) (k:ℝ)
def twoAction (k : ℤ) (ψ : ℝ → Two) (b : ℝ) : Two :=
  twoPrincipal b (deriv ψ b) + twoPotential k b (ψ b)

/-- The unshifted charge-one two-component separated expression has gap one for
every integer circle type, in the physical angular height measure db. -/
theorem two_gap (k : ℤ) (ψ : ℝ → Two) (hψ : ContDiff ℝ ∞ ψ)
    (hs : tsupport ψ ⊆ Set.Ioo 0 1) :
    (∫ b in Set.Ioo (0:ℝ) 1, ‖ψ b‖^2) ≤ ∫ b in Set.Ioo (0:ℝ) 1, ‖twoAction k ψ b‖^2 := by
  apply Input2B2Gap581.b2_gap k (Input2B2Potential575.b2_potential_bounds k)
    twoPrincipal (twoPotential k) _ _ ψ hψ hs
  · intro b y
    ext i
    fin_cases i <;> simp [twoPrincipal,rho]
  · intro b y
    ext i
    fin_cases i <;> simp [twoPotential,rho]

end Input2ConeComparison
#print axioms Input2ConeComparison.two_gap

/-
Packet 101 -- frozen data module (parent-owned, frozen at claim+5 minutes).

The definitions below are the frozen 101 plan's literal mathematical text.
Nothing here redefines `potential100`, `mass100`, `R096`, `S096`, `p096`,
`uMer086` or `vMer086`.  `potential101` / `margin101` are exactly the plan's

  V(n,q,r,h) = KWPotential100.potential100 (n:ℝ) h (uMer086 q r h) (vMer086 q r h)
  L(n,q,r,h) = ((n:ℝ)-2)^2 / KWPhysK2096.p096 h
                 * KWPotential100.mass100 (uMer086 q r h) (vMer086 q r h)

specialised to the ACTUAL original fields.  `rSum101`, `sSum101` and `mass101`
are the three literal pieces of `potential100` at those fields; they are the
lane deliverables, and `potential_split101` is the (definitional) split the
parent join consumes.

`noncomputable` on every real-valued definition (PI check angular-054-claude-02).
-/
import PotentialFinal100
import ActualIntegrals004

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPotentialIntegral101

open Finset
open KWInteger084
open KWData086

/-- The actual R quadratic sum at the original meridian fields (lane A). -/
noncomputable def rSum101 (q : Pair084) (r h : ℝ) : ℝ :=
  ∑ i : Fin 24, ∑ j : Fin 24,
    (uMer086 q r h i * KWPhysK2096.R096 h i j * uMer086 q r h j
      + vMer086 q r h i * KWPhysK2096.R096 h i j * vMer086 q r h j)

/-- The actual S mixed sum at the original meridian fields (lane B).  The sign
and the `v _ * S * u _` order are the frozen ones; no transpose is applied. -/
noncomputable def sSum101 (q : Pair084) (r h : ℝ) : ℝ :=
  ∑ i : Fin 24, ∑ j : Fin 24,
    vMer086 q r h i * KWPhysK2096.S096 h i j * uMer086 q r h j

/-- The literal unweighted Euclidean mass at the original fields (lane C).
This is `mass100`, NOT the Gram-weighted `KWIntegrability004.massEnergy004`. -/
noncomputable def mass101 (q : Pair084) (r h : ℝ) : ℝ :=
  KWPotential100.mass100 (uMer086 q r h) (vMer086 q r h)

/-- **V.**  The actual scalar angular potential along the original meridian. -/
noncomputable def potential101 (n : ℤ) (q : Pair084) (r h : ℝ) : ℝ :=
  KWPotential100.potential100 (n : ℝ) h (uMer086 q r h) (vMer086 q r h)

/-- **L.**  The actual high-mode margin `((n-2)^2 / p) * mass`. -/
noncomputable def margin101 (n : ℤ) (q : Pair084) (r h : ℝ) : ℝ :=
  ((n : ℝ) - 2) ^ 2 / KWPhysK2096.p096 h * mass101 q r h

/-- The frozen open interior height interval, with Lebesgue volume. -/
def I101 : Set ℝ := Set.Ioo (0 : ℝ) 1

/-- `potential100` at the actual fields IS the sum of the three lane pieces.
Definitional: `potential100` is literally this sum. -/
theorem potential_split101 (n : ℤ) (q : Pair084) (r h : ℝ) :
    potential101 n q r h
      = rSum101 q r h
        + ((n : ℝ) ^ 2 / KWPhysK2096.p096 h + 2) * mass101 q r h
        + 2 * (n : ℝ) * sSum101 q r h := rfl

/-- `margin101` is `(n-2)^2` times the `p`-weighted mass. -/
theorem margin_eq101 (n : ℤ) (q : Pair084) (r h : ℝ) :
    margin101 n q r h
      = ((n : ℝ) - 2) ^ 2 * (mass101 q r h / KWPhysK2096.p096 h) := by
  unfold margin101; ring

/-- The pointwise mass is nonnegative. -/
theorem mass_nonneg101 (q : Pair084) (r h : ℝ) : 0 ≤ mass101 q r h := by
  unfold mass101 KWPotential100.mass100
  exact Finset.sum_nonneg fun i _ => by positivity

end KWPotentialIntegral101

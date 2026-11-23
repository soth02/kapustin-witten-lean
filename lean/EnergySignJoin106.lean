/-
Packet 106 (frozen B5-S plan) -- the PARENT's conditional sign implication.

This module carries the whole missing 106 implication *conditionally* on the
normalized physical identity, so that it can be compiled while lane A proves
that identity.  It adds NO analytic, integrability, endpoint, coefficient,
matrix or positivity premise beyond the identity itself: the two sign facts
are the already-accepted 103 square sign and the already-accepted 102 potential
sign, both stated on the original core/mode assumptions.

  * `KWReduced103.square_nonneg103` is POINTWISE on `I101 = Set.Ioo (0:ℝ) 1`;
    it is integrated with `MeasureTheory.setIntegral_nonneg` on the restricted
    measure's actual domain (`measurableSet_Ioo`).  Pointwise positivity is not
    strict integrated positivity and none is claimed.
  * `KWPotentialClosed102.actual_potential_integral_nonneg102` is already the
    integrated statement, on `I101`.  `I101` is *definitionally* `Set.Ioo 0 1`
    (105's `I101_eq105` is `rfl`), so no measure or domain is changed here.
  * The physical factor `2 * Real.pi` is strictly positive (`Real.pi_pos`).

Every integral below is a Lebesgue `volume` integral over `Set.Ioo (0:ℝ) 1`.
`p = 1 - h^2` stays inside `square103`; the `du - u/h` / `dv - v/h` shifts and
both fields' mass are untouched.
-/
import ReducedData103
import PotentialClosed102
-- `E085` itself: the UNCHANGED accepted 085 energy definition.  Without this
-- import `KWEnergy085.E085` elaborates to `sorry` inside the statement
-- (observed in this packet's attempt01 receipt) rather than failing loudly.
import EnergyData085

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory

noncomputable section

namespace KWSignJoin106

open KWInteger084

/-- The accepted 103 pointwise square sign, integrated over the actual domain.
No premise beyond the frozen core/mode data is used: `square103` is nonnegative
at every height of `Set.Ioo (0:ℝ) 1`. -/
theorem square_integral_nonneg106 (q : Pair084) (r : ℝ) :
    0 ≤ ∫ h in Set.Ioo (0:ℝ) 1, KWReduced103.square103 q r h :=
  setIntegral_nonneg measurableSet_Ioo fun h hh =>
    KWReduced103.square_nonneg103 q r hh

/-- The accepted 102 potential sign, transported to the literal `Set.Ioo 0 1`
integral.  `KWPotentialIntegral101.I101` is definitionally this set, so the
transport is `rfl` and changes no measure, domain or integrand. -/
theorem potential_integral_nonneg106 (n : ℤ) (q : Pair084) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r) :
    0 ≤ ∫ h in Set.Ioo (0:ℝ) 1, KWPotentialIntegral101.potential101 n q r h :=
  KWPotentialClosed102.actual_potential_integral_nonneg102 n q hq r hr hn hm

/-- **The parent's conditional sign implication.**  Given ONLY the normalized
physical identity (lane A's target), the original physical energy is
nonnegative.  Every other ingredient is an accepted supplier. -/
theorem energy_nonneg_of_identity106 (n : ℤ) (q : Pair084) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r)
    (hid : KWEnergy085.E085 q hq r hr
      = (2 * Real.pi) *
        ((∫ h in Set.Ioo (0:ℝ) 1, KWReduced103.square103 q r h)
          + ∫ h in Set.Ioo (0:ℝ) 1, KWPotentialIntegral101.potential101 n q r h)) :
    0 ≤ KWEnergy085.E085 q hq r hr := by
  rw [hid]
  have hfac : (0:ℝ) ≤ 2 * Real.pi := by positivity
  have hsum : (0:ℝ) ≤ (∫ h in Set.Ioo (0:ℝ) 1, KWReduced103.square103 q r h)
      + ∫ h in Set.Ioo (0:ℝ) 1, KWPotentialIntegral101.potential101 n q r h :=
    add_nonneg (square_integral_nonneg106 q r)
      (potential_integral_nonneg106 n q hq r hr hn hm)
  exact mul_nonneg hfac hsum

end KWSignJoin106

end

#check @KWSignJoin106.square_integral_nonneg106
#check @KWSignJoin106.potential_integral_nonneg106
#check @KWSignJoin106.energy_nonneg_of_identity106
#print axioms KWSignJoin106.square_integral_nonneg106
#print axioms KWSignJoin106.potential_integral_nonneg106
#print axioms KWSignJoin106.energy_nonneg_of_identity106

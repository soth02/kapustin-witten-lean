/-
Packet 102 -- **P102, unconditional.**

The last extra premise of the accepted 101 potential-integral child is gone.  The
hypotheses below are EXACTLY the original ones: a core pair, a positive radius,
an integer mode `2 ≤ n`, and the integer all-angle mode law `Mode084` including
its pole.  `potential101`, `margin101` and `I101 = Set.Ioo 0 1` are the accepted
101 objects, unchanged; all integrals are Lebesgue volume integrals.
-/
import RActual102

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPotentialClosed102

open KWInteger084 KWPotentialIntegral101

/-- **P102.**  Actual potential and margin are integrable on `Ioo 0 1`, and the
margin integral is a lower bound for the potential integral. -/
theorem actual_potential_integral102 (n : ℤ) (q : Pair084) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r) :
    MeasureTheory.IntegrableOn (potential101 n q r) I101 ∧
    MeasureTheory.IntegrableOn (margin101 n q r) I101 ∧
    (∫ h in I101, margin101 n q r h) ≤ (∫ h in I101, potential101 n q r h) :=
  actual_potential_integral101 KWRActual102.r_clauses102 n q hq r hr hn hm

/-- **Required export.**  The actual potential integral is nonnegative. -/
theorem actual_potential_integral_nonneg102 (n : ℤ) (q : Pair084) (hq : PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r) :
    0 ≤ ∫ h in I101, potential101 n q r h :=
  actual_potential_integral_nonneg101 KWRActual102.r_clauses102 n q hq r hr hn hm

end KWPotentialClosed102

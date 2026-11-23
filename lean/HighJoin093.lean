/-
Packet 093 FINAL JOIN — the unconditional high-mode actual admission.

Every supplier binder of `KWHighActual093.high_mode_actual_admission093_of` is
discharged here from a COMPILED lane theorem:

  * lane A  `KWHighPole093.highPole093`          — the original all-angle high-mode pole law,
  * lane B  `KWLaneB093.finiteChartBounds093`    — finite-coordinate aggregation of accepted `chartBounds092`,
  * lane C  `KWHighTrace093.uvMer_contDiffOn093`, `uvMer_collar093`,
            `uMer_chart_agree093`, `vMer_chart_agree093`, `poleCap093`.

The resulting statement assumes ONLY the original core, radius and integer-mode
conditions.  No pole-zero, bound, collar, reconstruction, sign, integrability,
matrix-certificate, spectral-invertibility or supplied `ClassT` membership
survives as a hypothesis.
-/
import HighActual093
import HighPole093
import FiniteChartBounds093
import HighTrace093

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace KWHighJoin093

open KWInteger084
open KWZeroPole092
open KWHigh093

/-- **Packet 093 primary target `P093`, unconditional.**

For every original pair `p` satisfying the original core predicate, every radius
`r > 0`, and every integer `n ≥ 2` such that the ORIGINAL field carries the
original integer mode law `Mode084 n p r`:

* the original pole value is the zero 24-vector, and
* the actual 24-coordinate meridians lie in the explicit analytic class
  `ClassT093 n p r` — smooth of infinite order on `Ioo 0 1`, vanishing on one
  common equatorial collar, obeying ONE common `C` and threshold `ρ < 1` for the
  `O(s)` value bound and the `s`-WEIGHTED actual-derivative bound, tending to
  zero at the left pole filter, and retaining the actual smooth cap witness,
  its ray agreement and the original `Xi084` mode reconstruction. -/
theorem high_mode_actual_admission093
    (n : ℤ) (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n p r) :
    poleValue092 p r = 0 ∧ ClassT093 n p r :=
  KWHighActual093.high_mode_actual_admission093_of
    (fun m q t hm' hmode => KWHighPole093.highPole093 m q t hm' hmode)
    (fun _G _y _ρ₀ hG hG0 h1 h2 hagree =>
      KWLaneB093.finiteChartBounds093 hG hG0 h1 h2 hagree)
    (fun q hq t i => KWHighTrace093.uvMer_contDiffOn093 q hq t i)
    (fun q hq t ht => KWHighTrace093.uvMer_collar093 q hq t ht)
    (fun q t h h0 h1 i => KWHighTrace093.uMer_chart_agree093 q t h h0 h1 i)
    (fun q t h h0 h1 i => KWHighTrace093.vMer_chart_agree093 q t h h0 h1 i)
    (fun q hq t => KWHighTrace093.poleCap093 q hq t)
    n p hp r hr hn hm

end KWHighJoin093

#check @KWHighJoin093.high_mode_actual_admission093
#print axioms KWHighJoin093.high_mode_actual_admission093

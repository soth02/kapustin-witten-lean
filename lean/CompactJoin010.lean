/-
Branch actual-compact-join-010, B4 compact join, part 2.

The FTC consumer.  This module supplies clause 3 of the obligation card CONDITIONALLY
on the three compact integrabilities of clause 2 (`f`, `D`, `Vraw` on `a..b`), which
this branch does NOT prove.  The `deriv J` integrability of clause 2 is NOT assumed:
it is derived here from the pointwise join.

Every hypothesis below is either an ORIGINAL domain hypothesis or one of the three
named integrabilities; no regularity, structural or coefficient premise is added.
-/
import CompactData010
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWCompact010

open MeasureTheory intervalIntegral
open KWPhysK2096 KWProfileData090 KWData086 KWInteger084
open KWJet009 KWCurrent009

/-- The eighth integrand of clause 2 is FREE: on `a..b` the genuine current
derivative agrees with `f - D - Vraw`, so it inherits their integrability. -/
theorem derivJ_integrable010 (n : ℤ) (q : Pair084) (r a b : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hn : 2 ≤ n) (hmode : Mode084 n q r)
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hf : IntervalIntegrable (fun h => f010 n q r h) volume a b)
    (hD : IntervalIntegrable (fun h => D010 q r h) volume a b)
    (hV : IntervalIntegrable (fun h => Vraw010 n q r h) volume a b) :
    IntervalIntegrable (fun h => deriv (fun t : ℝ => J010 n q r t) h) volume a b := by
  refine ((hf.sub hD).sub hV).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Set.uIoc_of_le hab.le] at hx
  exact ((current_derivative010 n q r x hq hr hn hmode
    (ha.trans hx.1) (lt_of_le_of_lt hx.2 hb)).deriv).symm

/-- **B4 clause 3, conditional on the clause-2 integrabilities.**  The frozen
consumer statement, with the exact boundary orientation `J b - J a` and the RAW
potential (no `+2*mass`). -/
theorem actual_compact_density010_of (n : ℤ) (q : Pair084) (r a b : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hn : 2 ≤ n) (hmode : Mode084 n q r)
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hf : IntervalIntegrable (fun h => f010 n q r h) volume a b)
    (hD : IntervalIntegrable (fun h => D010 q r h) volume a b)
    (hV : IntervalIntegrable (fun h => Vraw010 n q r h) volume a b) :
    (∫ h in a..b, f010 n q r h)
      = (∫ h in a..b, D010 q r h) + (∫ h in a..b, Vraw010 n q r h)
        + current009 n q r b - current009 n q r a := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => J010 n q r t)
        (f010 n q r x - D010 q r x - Vraw010 n q r x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    exact current_derivative010 n q r x hq hr hn hmode
      (lt_of_lt_of_le ha hx.1) (lt_of_le_of_lt hx.2 hb)
  have hint : IntervalIntegrable
      (fun h => f010 n q r h - D010 q r h - Vraw010 n q r h) volume a b :=
    (hf.sub hD).sub hV
  have key := integral_eq_sub_of_hasDerivAt hderiv hint
  rw [integral_sub (hf.sub hD) hV, integral_sub hf hD] at key
  show _ = _
  simp only [J010] at key
  linarith [key]

end KWCompact010

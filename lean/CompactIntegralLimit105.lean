/-
Packet 105, LANE A -- the generic compact-window integral limit.

For ANY real function integrable on the open height interval `Ioo 0 1`, and ANY
pair of sequences of endpoints `a k`, `b k` with

    0 < a k < b k < 1     a k → 0     b k → 1,

the compact interval integrals converge to the set integral over `Ioo 0 1`.

NO monotonicity of `a` or `b` is assumed: the windows `Ioc (a k) (b k)` need
not be nested, so `tendsto_setIntegral_of_monotone` is NOT applicable.  The
faithful library route is Mathlib's a.e.-cover machinery, whose hypothesis is
exactly "a.e. point is eventually in the window":

    MeasureTheory.AECover.integral_tendsto_of_countably_generated

applied to the ORIGINAL Lebesgue measure restricted to `Ioo 0 1`.  The two
endpoint null sets are handled by the actual theorems, not by hand:

  * `intervalIntegral.integral_of_le` converts `∫ x in a..b` to `∫ x in Ioc a b`
    (this is the DEFINITION of the interval integral for `a ≤ b`, so the choice
    of `Ioc` over `Ioo`/`Icc` is immaterial for Lebesgue measure, which has no
    atoms -- but nothing here relies on that: the identity is exact);
  * `MeasureTheory.Measure.restrict_restrict_of_subset` turns the doubly
    restricted measure into the single restriction, using only
    `Ioc (a k) (b k) ⊆ Ioo 0 1`.

Measure: `MeasureTheory.volume` on `ℝ` throughout.  No packet object is imported.
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Filter Topology Set

noncomputable section

namespace KWLimitA105

/-- **Lane A primary supplier.**  Compact interior windows exhaust `Ioo 0 1`:
the interval integrals of any function integrable there converge to its set
integral.  No monotonicity, no continuity, no boundedness premise. -/
theorem compact_integral_limit105 {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo (0:ℝ) 1) volume)
    {a b : ℕ → ℝ}
    (hlo : ∀ k, 0 < a k) (hab : ∀ k, a k < b k) (hhi : ∀ k, b k < 1)
    (ha : Tendsto a atTop (nhds (0:ℝ)))
    (hb : Tendsto b atTop (nhds (1:ℝ))) :
    Tendsto (fun k => ∫ h in (a k)..(b k), f h) atTop
      (nhds (∫ h in Set.Ioo (0:ℝ) 1, f h)) := by
  -- every window is an interior window
  have hsub : ∀ k, Set.Ioc (a k) (b k) ⊆ Set.Ioo (0:ℝ) 1 := by
    intro k x hx
    exact ⟨(hlo k).trans hx.1, lt_of_le_of_lt hx.2 (hhi k)⟩
  -- the windows are an a.e. cover of `Ioo 0 1` for the restricted Lebesgue measure
  have hcov : AECover (volume.restrict (Set.Ioo (0:ℝ) 1)) atTop
      (fun k => Set.Ioc (a k) (b k)) := by
    constructor
    · filter_upwards
        [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo (0:ℝ) 1))] with x hx
      filter_upwards [ha.eventually_lt_const hx.1, hb.eventually_const_lt hx.2] with k h1 h2
      exact ⟨h1, h2.le⟩
    · intro k
      exact measurableSet_Ioc
  have hlim := hcov.integral_tendsto_of_countably_generated hf
  -- each restricted-measure window integral IS the interval integral
  have hpt : ∀ k, (∫ x in Set.Ioc (a k) (b k), f x ∂(volume.restrict (Set.Ioo (0:ℝ) 1)))
      = ∫ h in (a k)..(b k), f h := by
    intro k
    rw [intervalIntegral.integral_of_le (hab k).le,
      MeasureTheory.Measure.restrict_restrict_of_subset (hsub k)]
  exact hlim.congr hpt

end KWLimitA105

end

#check @KWLimitA105.compact_integral_limit105
#print axioms KWLimitA105.compact_integral_limit105

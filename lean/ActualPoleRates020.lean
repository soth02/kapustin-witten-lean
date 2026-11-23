/-
Job zero-pole-rates-020 — module 2: COMMON SQUARE-ROOT DECAY ON `Z`.

Module 1 proved that the chart-origin value of every `Z` raw coordinate is `0`.
The accepted `common_pack015` supplies ONE pair `(η, L)`, chosen BEFORE any
coordinate, with the Lipschitz-at-origin increment bound

    ∀ k, ∀ t, |t| ≤ η → |chart015 q r k t - chart015 q r k 0| ≤ L * |t|

and `ray015` identifies the actual raw meridian profile at height `h` with the
chart coordinate at the ray parameter `t = sqrt (1 - h^2)`.  Substituting the
zero origin value turns the increment bound into an absolute bound.  The witness
order is preserved: `η` and `L` are produced before the coordinate quantifier, so
the delivered rate is COMMON to all twenty-four `Z` coordinates and both halves.

Nothing here assumes a rate, a sign, an integrability or a decomposition premise;
`L` and `η` come only from the accepted 015 pack, and the zero origin value only
from module 1.
-/
import PoleZeros020

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWPoleRates020

open KWInteger084 KWActual070 KWPassage019 KWBounds015

/-! ### 1. The one-coordinate transfer. -/

/-- The raw ray parameter is nonnegative, and `|t| = t`. -/
theorem abs_sqrt020 (h : ℝ) : |Real.sqrt (1 - h ^ 2)| = Real.sqrt (1 - h ^ 2) :=
  abs_of_nonneg (Real.sqrt_nonneg _)

/-- **Single-coordinate transfer.**  If the chart origin value of a raw coordinate
`k` vanishes and `(η, L)` is any increment pair for `k`, then the ACTUAL profile
obeys the square-root bound on the pole collar. -/
theorem rate_of_zero_origin020 (q : Pair084) (r : ℝ) (k : Sum (Fin 24) (Fin 24))
    (η L : ℝ) (hlip : ∀ t : ℝ, |t| ≤ η → |chart015 q r k t - chart015 q r k 0| ≤ L * |t|)
    (hzero : chart015 q r k 0 = 0)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (hs : Real.sqrt (1 - h ^ 2) ≤ η) :
    |profile015 q r k h| ≤ L * Real.sqrt (1 - h ^ 2) := by
  have habs : |Real.sqrt (1 - h ^ 2)| ≤ η := by rw [abs_sqrt020]; exact hs
  have hb := hlip (Real.sqrt (1 - h ^ 2)) habs
  rw [hzero, sub_zero, abs_sqrt020] at hb
  rw [ray015 q r h hh0 hh1 k]
  exact hb

/-! ### 2. THE PRIMARY RATE CLAUSE. -/

/-- **THE PRIMARY RATE CLAUSE.**  On the original core pair, positive radius and
the actual winding-zero mode law there are a collar `η > 0` and a single constant
`L ≥ 0`, both chosen BEFORE the coordinate, such that EVERY raw coordinate of the
precise set `Z` — real half AND imaginary half — decays at the common square-root
rate `L * sqrt (1 - h^2)` on the pole collar. -/
theorem actual_pole_rates020 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    ∃ η L : ℝ, 0 < η ∧ 0 ≤ L ∧
      ∀ j ∈ Zset020, ∀ h : ℝ, 0 < h → h < 1 → Real.sqrt (1 - h ^ 2) ≤ η →
        |profile015 q r (Sum.inl j) h| ≤ L * Real.sqrt (1 - h ^ 2) ∧
        |profile015 q r (Sum.inr j) h| ≤ L * Real.sqrt (1 - h ^ 2) := by
  obtain ⟨η, L, P, hη, hL, hP, hall⟩ := common_pack015 q hq r
  refine ⟨η, L, hη, hL, ?_⟩
  intro j hj h hh0 hh1 hs
  obtain ⟨hzre, hzim⟩ := chart_origin_zero020 q r hm j hj
  obtain ⟨-, hlipre, -, -⟩ := hall (Sum.inl j)
  obtain ⟨-, hlipim, -, -⟩ := hall (Sum.inr j)
  exact ⟨rate_of_zero_origin020 q r (Sum.inl j) η L hlipre hzre h hh0 hh1 hs,
         rate_of_zero_origin020 q r (Sum.inr j) η L hlipim hzim h hh0 hh1 hs⟩

/-- **The full delivered interface**: the exact vanishing set AND the common rate,
in one statement, for the `Z0-PASS-F-Lean` consumer. -/
theorem pole_zeros_and_rates020 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    (∀ j ∈ Zset020,
        (X070 q.1 q.2 r northPole019 j).re = 0 ∧
        (X070 q.1 q.2 r northPole019 j).im = 0) ∧
    ∃ η L : ℝ, 0 < η ∧ 0 ≤ L ∧
      ∀ j ∈ Zset020, ∀ h : ℝ, 0 < h → h < 1 → Real.sqrt (1 - h ^ 2) ≤ η →
        |profile015 q r (Sum.inl j) h| ≤ L * Real.sqrt (1 - h ^ 2) ∧
        |profile015 q r (Sum.inr j) h| ≤ L * Real.sqrt (1 - h ^ 2) :=
  ⟨pole_zeros020 q hq r hr hm, actual_pole_rates020 q hq r hr hm⟩

#print axioms actual_pole_rates020
#print axioms pole_zeros_and_rates020
#print axioms rate_of_zero_origin020

end KWPoleRates020

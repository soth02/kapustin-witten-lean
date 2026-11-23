/-
Packet 093 LANE B — FINITE-COORDINATE aggregation of the accepted 092 chart
estimate.

Nothing here is a new analytic argument.  The mean-value / `C¹` work is the
ACCEPTED `KWLaneB092.chartBounds092`; this module only

  * SPECIALIZES it, once per coordinate `i`, to the three-slot chart that carries
    the single real coordinate `G · i` in SLOT 2 (slot 2 is the slot 092 gives the
    `O(s)` decay and the weighted derivative bound to), and
  * AGGREGATES the resulting per-coordinate constants and left thresholds with
    finite `Finset.sup'` maxima over an arbitrary nonempty `Fintype` index.

Two properties of the conclusion are load-bearing and are preserved verbatim.

  * The derivative bound carries the WEIGHT `s h = √(1 - h²)`.  It is
    `s * |y'| ≤ C`, never `|y'| ≤ C`.  The unweighted form is FALSE: for the
    smooth chart `G q = q.1` one gets `y h = s h` and `y' h = -h / s h`, which is
    unbounded as `h → 1⁻`.  `ControlB093.lean` compiles that witness.
  * The common left threshold stays STRICTLY below `1`.  `Finset.sup'_lt_iff`
    is what keeps `ρ < 1` after the finite maximum; a maximum taken as `1` would
    make the conclusion vacuous.

Agreement between the profile and the chart ray is required on an explicit OPEN
left neighbourhood `Ioo ρ₀ 1`, exactly as in 092, so that the ACTUAL derivatives
agree and not merely the values at one point.

No actual field, mode law, pole equation, sign or integrability statement is
assumed or produced here.  `G` and `y` are arbitrary.
-/
import ChartBounds092

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWLaneB093

open Set Filter Topology

/-! ### 1. One coordinate at a time. -/

/-- The accepted 092 estimate, specialized to a SINGLE real coordinate `i` of an
arbitrary finite-dimensional chart, by placing that coordinate in slot `2`. -/
theorem oneCoordBound093 {ι : Type*} {G : ℝ × ℝ → (ι → ℝ)} {y : ℝ → (ι → ℝ)}
    {ρ₀ : ℝ} (i : ι)
    (hG : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => G q i) (0, 0))
    (hG0 : G (0, 0) i = 0)
    (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ < 1)
    (hagree : ∀ h ∈ Set.Ioo ρ₀ 1, y h i = G (Real.sqrt (1 - h ^ 2), 0) i) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ ρ₀ ≤ ρ ∧ ρ < 1 ∧
      (∀ h ∈ Set.Ioo ρ 1,
          |y h i| ≤ C * Real.sqrt (1 - h ^ 2) ∧
          Real.sqrt (1 - h ^ 2) * |deriv (fun t : ℝ => y t i) h| ≤ C) ∧
      Filter.Tendsto (fun h : ℝ => y h i)
        (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds 0) := by
  have hF : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => ![(0 : ℝ), 0, G q i]) (0, 0) := by
    refine contDiffAt_pi.2 (fun j => ?_)
    fin_cases j
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact hG
  have hF2 : (fun q : ℝ × ℝ => ![(0 : ℝ), 0, G q i]) (0, 0) 2 = 0 := hG0
  have hag : ∀ h ∈ Set.Ioo ρ₀ 1,
      (fun h : ℝ => ![(0 : ℝ), 0, y h i]) h
        = (fun q : ℝ × ℝ => ![(0 : ℝ), 0, G q i]) (Real.sqrt (1 - h ^ 2), 0) := by
    intro h hh
    funext j
    fin_cases j
    · rfl
    · rfl
    · exact hagree h hh
  obtain ⟨Ci, ri, hCi0, hri0, hri1, hb, ht⟩ :=
    KWLaneB092.chartBounds092 hF hF2 hρ₀ hρ₀1 hag
  refine ⟨Ci, ri, hCi0, hri0, hri1, ?_, ht⟩
  intro h hh
  obtain ⟨-, -, hval, hder⟩ := hb h hh
  exact ⟨hval, hder 2⟩

/-! ### 2. The finite aggregation: ONE constant and ONE threshold for ALL
coordinates. -/

/-- **Packet 093 lane B primary target.**  Let `G` be a chart into an arbitrary
nonempty finite-index real vector `ι → ℝ`, `C¹` at the chart point in every
coordinate and VANISHING there in every coordinate, and let the profile `y` agree
with the ray restriction of `G` on an open left neighbourhood of the pole.  Then
there is a SINGLE constant `C` and a SINGLE threshold `ρ < 1` such that EVERY
coordinate satisfies the `O(s)` value bound and the `s`-WEIGHTED derivative
bound on `Ioo ρ 1`, and every coordinate tends to `0` at `1⁻`.

Purely generic: `G` and `y` are arbitrary, and `G (0,0) i = 0` is a HYPOTHESIS
supplied by the consumer (in packet 093 it comes from the actual pole law), not
something proved here. -/
theorem finiteChartBounds093 {ι : Type*} [Fintype ι] [Nonempty ι]
    {G : ℝ × ℝ → (ι → ℝ)} {y : ℝ → (ι → ℝ)} {ρ₀ : ℝ}
    (hG : ∀ i : ι, ContDiffAt ℝ 1 (fun q : ℝ × ℝ => G q i) (0, 0))
    (hG0 : ∀ i : ι, G (0, 0) i = 0)
    (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ < 1)
    (hagree : ∀ h ∈ Set.Ioo ρ₀ 1, ∀ i : ι, y h i = G (Real.sqrt (1 - h ^ 2), 0) i) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ ρ₀ ≤ ρ ∧ ρ < 1 ∧
      (∀ h ∈ Set.Ioo ρ 1, ∀ i : ι,
          |y h i| ≤ C * Real.sqrt (1 - h ^ 2) ∧
          Real.sqrt (1 - h ^ 2) * |deriv (fun t : ℝ => y t i) h| ≤ C) ∧
      (∀ i : ι, Filter.Tendsto (fun h : ℝ => y h i)
          (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds 0)) := by
  have key : ∀ i : ι, ∃ C ρ : ℝ, 0 ≤ C ∧ ρ₀ ≤ ρ ∧ ρ < 1 ∧
      (∀ h ∈ Set.Ioo ρ 1,
          |y h i| ≤ C * Real.sqrt (1 - h ^ 2) ∧
          Real.sqrt (1 - h ^ 2) * |deriv (fun t : ℝ => y t i) h| ≤ C) ∧
      Filter.Tendsto (fun h : ℝ => y h i)
        (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds 0) := by
    intro i
    exact oneCoordBound093 i (hG i) (hG0 i) hρ₀ hρ₀1
      (fun h hh => hagree h hh i)
  choose C ρ hC0 hρ0 hρ1 hbound htend using key
  -- the two FINITE maxima
  refine ⟨Finset.univ.sup' Finset.univ_nonempty C,
    Finset.univ.sup' Finset.univ_nonempty ρ, ?_, ?_, ?_, ?_, htend⟩
  · exact le_trans (hC0 (Classical.arbitrary ι))
      (Finset.le_sup' C (Finset.mem_univ (Classical.arbitrary ι)))
  · exact le_trans (hρ0 (Classical.arbitrary ι))
      (Finset.le_sup' ρ (Finset.mem_univ (Classical.arbitrary ι)))
  · -- the STRICT threshold survives the finite maximum
    exact (Finset.sup'_lt_iff Finset.univ_nonempty).2 (fun i _ => hρ1 i)
  · intro h hh i
    have hmem : h ∈ Set.Ioo (ρ i) 1 :=
      ⟨lt_of_le_of_lt (Finset.le_sup' ρ (Finset.mem_univ i)) hh.1, hh.2⟩
    obtain ⟨hv, hd⟩ := hbound i h hmem
    refine ⟨hv.trans ?_, hd.trans (Finset.le_sup' C (Finset.mem_univ i))⟩
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' C (Finset.mem_univ i))
      (Real.sqrt_nonneg _)

end KWLaneB093

#check @KWLaneB093.oneCoordBound093
#check @KWLaneB093.finiteChartBounds093
#print axioms KWLaneB093.oneCoordBound093
#print axioms KWLaneB093.finiteChartBounds093

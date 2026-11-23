/-
Packet 093 PARENT JOIN — the original high-mode actual admission.

This module contains the parent's own mathematics: the CONDITIONAL join
`high_mode_actual_admission093_of`, which takes the three lane suppliers as
EXPLICIT binders (never section variables) and produces the frozen 093 target on
the ORIGINAL objects.  The unconditional theorem `high_mode_actual_admission093`
lives in `HighJoin093.lean`, which discharges every binder from the compiled lane
theorems.

Nothing here is assumed about the physics beyond the original core, radius and
integer-mode conditions: the pole vanishing, the estimates, the collar, the
smooth reconstruction and the mode reconstruction are all SUPPLIED, and the last
conjunct is read straight off the original `Mode084` hypothesis.
-/
import HighAdmissionData093

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace KWHighActual093

open Set Filter Topology
open KWInteger084
open KWData086
open KWActual070
open KWTracePole070
open KWPole066
open KWZeroPole092
open KWHigh093
open scoped ContDiff

/-! ### The conditional parent join. -/

/-- **Packet 093 parent join (conditional form).**

Supplier `hA` is lane A's original all-angle high-mode pole law, `hB` is lane B's
finite-coordinate specialisation of the accepted `chartBounds092` at `Fin 24`,
and `hC1`-`hC4` are lane C's actual trace facts.  Every one is an explicit
binder.  The conclusion is the frozen 093 target verbatim. -/
theorem high_mode_actual_admission093_of
    (hA : ∀ (m : ℤ) (q : Pair084) (t : ℝ), 2 ≤ m → Mode084 m q t → poleValue092 q t = 0)
    (hB : ∀ (G : ℝ × ℝ → (Fin 24 → ℝ)) (y : ℝ → (Fin 24 → ℝ)) (ρ₀ : ℝ),
        (∀ i : Fin 24, ContDiffAt ℝ 1 (fun z : ℝ × ℝ => G z i) (0, 0)) →
        (∀ i : Fin 24, G (0, 0) i = 0) → 0 < ρ₀ → ρ₀ < 1 →
        (∀ h ∈ Set.Ioo ρ₀ 1, ∀ i : Fin 24, y h i = G (Real.sqrt (1 - h ^ 2), 0) i) →
        ∃ C ρ : ℝ, 0 ≤ C ∧ ρ₀ ≤ ρ ∧ ρ < 1 ∧
          (∀ h ∈ Set.Ioo ρ 1, ∀ i : Fin 24,
              |y h i| ≤ C * Real.sqrt (1 - h ^ 2) ∧
              Real.sqrt (1 - h ^ 2) * |deriv (fun s : ℝ => y s i) h| ≤ C) ∧
          (∀ i : Fin 24, Filter.Tendsto (fun h : ℝ => y h i)
              (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds 0)))
    (hC1 : ∀ (q : Pair084), PairCore084 q → ∀ (t : ℝ) (i : Fin 24),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun h : ℝ => uMer086 q t h i) (Set.Ioo (0 : ℝ) 1) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun h : ℝ => vMer086 q t h i) (Set.Ioo (0 : ℝ) 1))
    (hC2 : ∀ (q : Pair084), PairCore084 q → ∀ (t : ℝ), 0 < t →
        ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ h ∈ Set.Ioo (0 : ℝ) δ, ∀ i : Fin 24,
          uMer086 q t h i = 0 ∧ vMer086 q t h i = 0)
    (hC3u : ∀ (q : Pair084) (t h : ℝ), 0 < h → h < 1 → ∀ i : Fin 24,
        uMer086 q t h i = chartRe093 q t (s093 h, 0) i)
    (hC3v : ∀ (q : Pair084) (t h : ℝ), 0 < h → h < 1 → ∀ i : Fin 24,
        vMer086 q t h i = chartIm093 q t (s093 h, 0) i)
    (hC4 : ∀ (q : Pair084), PairCore084 q → ∀ (t : ℝ),
        ContDiffAt ℝ (∞ : WithTop ℕ∞) (poleChart070 q.1 q.2 t) (0, 0) ∧
        ∀ h ∈ Set.Ioo (0 : ℝ) 1,
          poleChart070 q.1 q.2 t (s093 h, 0) = traceProfile070 q.1 q.2 t h)
    -- the ORIGINAL hypotheses, and nothing else
    (n : ℤ) (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n p r) :
    poleValue092 p r = 0 ∧ ClassT093 n p r := by
  -- clause 1: the original high-mode pole law
  have hzero : poleValue092 p r = 0 := hA n p r hn hm
  -- the chart origin values therefore vanish, in BOTH real charts
  have horigin : poleChart070 p.1 p.2 r (0, 0) = 0 := by
    rw [poleChart_origin092 p r, hzero]
  have hRe0 : ∀ i : Fin 24, chartRe093 p r (0, 0) i = 0 := by
    intro i
    rw [chartRe093_apply093, horigin]
    simp
  have hIm0 : ∀ i : Fin 24, chartIm093 p r (0, 0) i = 0 := by
    intro i
    rw [chartIm093_apply093, horigin]
    simp
  -- C¹ of each chart coordinate at the chart origin (accepted 092 lemmas)
  have hReC : ∀ i : Fin 24, ContDiffAt ℝ 1 (fun z : ℝ × ℝ => chartRe093 p r z i) (0, 0) :=
    fun i => contDiffAt_chartCoord092 p hp r i
  have hImC : ∀ i : Fin 24, ContDiffAt ℝ 1 (fun z : ℝ × ℝ => chartIm093 p r z i) (0, 0) :=
    fun i => contDiffAt_chartCoordIm092 p hp r i
  -- lane B on the two ACTUAL charts, with the pole premise supplied by lane A
  have hhalf0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf1 : (1 : ℝ) / 2 < 1 := by norm_num
  have hagreeU : ∀ h ∈ Set.Ioo ((1 : ℝ) / 2) 1, ∀ i : Fin 24,
      uMer086 p r h i = chartRe093 p r (Real.sqrt (1 - h ^ 2), 0) i := by
    intro h hh i
    exact hC3u p r h (lt_trans hhalf0 hh.1) hh.2 i
  have hagreeV : ∀ h ∈ Set.Ioo ((1 : ℝ) / 2) 1, ∀ i : Fin 24,
      vMer086 p r h i = chartIm093 p r (Real.sqrt (1 - h ^ 2), 0) i := by
    intro h hh i
    exact hC3v p r h (lt_trans hhalf0 hh.1) hh.2 i
  obtain ⟨Cu, ρu, hCu0, hρu0, hρu1, hBu, hLu⟩ :=
    hB (chartRe093 p r) (fun h => uMer086 p r h) (1 / 2) hReC hRe0 hhalf0 hhalf1 hagreeU
  obtain ⟨Cv, ρv, hCv0, hρv0, hρv1, hBv, hLv⟩ :=
    hB (chartIm093 p r) (fun h => vMer086 p r h) (1 / 2) hImC hIm0 hhalf0 hhalf1 hagreeV
  refine ⟨hzero, hC1 p hp r, hC2 p hp r hr, ?_, ?_, hC4 p hp r, ?_⟩
  · -- clause 4: ONE constant and ONE threshold for all 48 coordinates
    refine ⟨max Cu Cv, max ρu ρv, le_trans hCu0 (le_max_left _ _), ?_,
      max_lt hρu1 hρv1, ?_⟩
    · exact lt_of_lt_of_le hhalf0 (le_trans hρu0 (le_max_left _ _))
    · intro h hh i
      have hhu : h ∈ Set.Ioo ρu 1 := ⟨lt_of_le_of_lt (le_max_left _ _) hh.1, hh.2⟩
      have hhv : h ∈ Set.Ioo ρv 1 := ⟨lt_of_le_of_lt (le_max_right _ _) hh.1, hh.2⟩
      obtain ⟨hu1, hu2⟩ := hBu h hhu i
      obtain ⟨hv1, hv2⟩ := hBv h hhv i
      have hs : (0 : ℝ) ≤ Real.sqrt (1 - h ^ 2) := Real.sqrt_nonneg _
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact le_trans hu1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
      · exact le_trans hv1 (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)
      · exact le_trans hu2 (le_max_left _ _)
      · exact le_trans hv2 (le_max_right _ _)
  · -- clause 5, first part: the coordinatewise left limits
    exact fun i => ⟨hLu i, hLv i⟩
  · -- clause 5, last part: the ORIGINAL mode reconstruction at the ORIGINAL angle
    intro h hh θ
    exact hm (meridian070 h) (meridian_unit070 h hh.1 hh.2)
      (by rw [meridian070_two]; exact hh.1) θ

end KWHighActual093

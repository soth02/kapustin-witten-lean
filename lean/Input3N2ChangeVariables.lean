import Input3N2Geometry
import Input3N2Bands
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3Shell
set_option autoImplicit false
namespace Input3N2

theorem move_zero (j : Fin 3) (p : Point) : move j 0 p = p := by simp [move]

theorem region_shift (p q : Point) (j : Fin 3) (t a b : ℝ) (C : Set ℝ) :
    shift j t q ∈ region p a b C ↔ q ∈ region (move j (-t) p) a b C := by
  have H := radius_move j t (move j (-t) p) q
  rw [move_add,neg_add_cancel,move_zero] at H
  change (rT p (shift j t q)/p 3 ∈ Ioc a b ∧ shift j t q 3 ∈ C) ↔
    (rT (move j (-t) p) q/(move j (-t) p) 3 ∈ Ioc a b ∧ q 3 ∈ C)
  rw [radius_shift,H,shift_height,move_height]

theorem translate_integral (p : Point) (j : Fin 3) (i : Fin 5) (t a b : ℝ) {C : Set ℝ} (hC : MeasurableSet C) :
    (∫ q in region p a b C, physical i (move j t p) q ∂sourceMeasure) =
    ∫ q in region (move j (-t) p) a b C, physical i p q ∂sourceMeasure := by
  classical
  rw [← integral_indicator (region_meas p a b hC),← integral_indicator (region_meas _ a b hC)]
  let D := region p a b C
  let f := D.indicator (physical i (move j t p))
  have hg : Measurable f := (measurable_physical i _).indicator (region_meas _ _ _ hC)
  have hp := shift_source j t
  have H := integral_map (μ := sourceMeasure) hp.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hp.map_eq] at H
  change (∫ q, f q ∂sourceMeasure) = _
  rw [H]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  have he := region_shift p q j t a b C
  by_cases h : q ∈ region (move j (-t) p) a b C
  · change D.indicator _ (shift j t q) = _
    rw [indicator_of_mem (he.mpr h),indicator_of_mem h,physical_shift,physical_move]
  · change D.indicator _ (shift j t q) = _
    rw [indicator_of_not_mem (mt he.mp h),indicator_of_not_mem h]

/-- Membership in an open/closed hard shell can change only within the two
boundary bands, with lower endpoints still strict. -/
theorem boundary_bands {a b r s δ : ℝ} (hg : |s-r| ≤ δ) (hd : ¬ (r ∈ Ioc a b ↔ s ∈ Ioc a b)) :
    r ∈ Ioc (a-δ) (a+δ) ∨ r ∈ Ioc (b-δ) (b+δ) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hg
  obtain ⟨h₁,h₂⟩ := abs_le.mp hg
  simp only [mem_Ioc] at *
  by_contra! h
  apply hd
  constructor
  · rintro ⟨hra,hrb⟩
    constructor
    · by_contra! hs
      have hh := h.1 (by linarith : a-δ<r)
      linarith
    · by_contra! hs
      have hh := h.2 (by linarith : b-δ<r)
      linarith
  · rintro ⟨hsa,hsb⟩
    constructor
    · by_contra! hr
      have hh := h.1 (by linarith : a-δ<r)
      linarith
    · by_contra! hr
      have hh := h.2 (by linarith : b-δ<r)
      linarith

end Input3N2

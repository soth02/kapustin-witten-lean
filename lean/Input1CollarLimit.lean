import Input1HardySlot072Consumer
import Input1AreaPositive059
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open MeasureTheory Filter KWKerRealSourceBindCore717
open scoped Topology
namespace Input1CollarLimit

/-- The two-sided collar is measured on the open upper hemisphere. -/
def collar (e : ℝ) : Set Sphere := {p | e ≤ tau p ∧ tau p ≤ 2*e}

theorem measurable_collar (e : ℝ) : MeasurableSet (collar e) :=
  (measurableSet_le measurable_const continuous_tau.measurable).inter
    (measurableSet_le continuous_tau.measurable measurable_const)

theorem hardy_collar_limit (w : Sphere → ℝ) (hw : Integrable w area) :
    Tendsto (fun e : ℝ => ∫ p in collar e, w p ∂area) (𝓝[>] 0) (𝓝 0) := by
  classical
  have hm (e : ℝ) := (hw.indicator (measurable_collar e)).aestronglyMeasurable
  have hb (e : ℝ) : ∀ᵐ p ∂area, ‖(collar e).indicator w p‖ ≤ ‖w p‖ :=
    Eventually.of_forall fun p => by
      by_cases h : p ∈ collar e <;> simp [Set.indicator, h]
  have hu : ∀ᵐ p ∂area, p ∈ upper := ae_restrict_mem upper_open.measurableSet
  have ht : Tendsto (fun e : ℝ => 2*e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))) :
        Tendsto (fun e : ℝ => 2*e) (𝓝[>] 0) (𝓝 (2*0)))
  have hl : ∀ᵐ p ∂area, Tendsto (fun e : ℝ => (collar e).indicator w p) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    filter_upwards [hu] with p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually_lt_const (show 0 < tau p from hp)] with e he
    have hn : p ∉ collar e := fun h => (not_le.mpr he) h.2
    simp [Set.indicator, hn]
  have h := tendsto_integral_filter_of_dominated_convergence (fun p => ‖w p‖)
    (Eventually.of_forall hm) (Eventually.of_forall hb) hw.norm hl
  simpa only [integral_indicator (measurable_collar _), integral_zero] using h

/-- The squared cutoff mass converges to the actual mass. Only the upper
hemisphere contributes, so the representative needs no equatorial value. -/
theorem cutoff_mass_limit (g : Sphere → V) (hg : Integrable (fun p => ‖g p‖^2) area)
    (χ : ℝ → ℝ → ℝ) (hm : ∀ e > 0, Measurable (χ e))
    (hχ : ∀ e > 0, ∀ t, χ e t ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ e > 0, ∀ t, 2*e ≤ t → χ e t = 1) :
    Tendsto (fun e : ℝ => ∫ p, ‖χ e (tau p) • g p‖^2 ∂area)
      (𝓝[>] 0) (𝓝 (∫ p, ‖g p‖^2 ∂area)) := by
  have hepos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖g p‖^2)
  · filter_upwards [hepos] with e he
    simp only [norm_smul, mul_pow]
    exact (((hm e he).comp continuous_tau.measurable).norm.pow_const 2).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · filter_upwards [hepos] with e he
    apply Eventually.of_forall
    intro p
    obtain ⟨hc0,hc1⟩ := hχ e he (tau p)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hc0, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc1)])
  · exact hg
  · filter_upwards [show ∀ᵐ p ∂area, p ∈ upper from ae_restrict_mem upper_open.measurableSet] with p hp
    apply tendsto_const_nhds.congr'
    have small : ∀ᶠ e : ℝ in 𝓝[>] 0, e < tau p / 2 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos (show 0 < tau p from hp)))
    filter_upwards [small, hepos] with e hsmall he
    rw [hone e he (tau p) (by linarith), one_smul]

theorem gap_bound (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ)) :
    (5/4 : ℝ) ≤ 2 - lambda*(lambda-1) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ lambda + 1/2 by linarith)]

theorem zero_on_upper (g : Sphere → V) (hc : ContinuousOn g upper)
    (hzero : ∀ᵐ p ∂area, g p = 0) : ∀ p ∈ upper, g p = 0 := by
  let S := {p : Sphere | p ∈ upper ∧ g p ≠ 0}
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    filter_upwards [upper_open.mem_nhds hp.1,
      (hc.continuousAt (upper_open.mem_nhds hp.1)).eventually_ne hp.2] with q hu hn
    exact ⟨hu,hn⟩
  have hnull : area S = 0 := measure_mono_null (fun p hp => hp.2) (ae_iff.mp hzero)
  intro p hp
  by_contra hn
  exact (Input1AreaPositive059.area_pos_of_isOpen S hopen ⟨p,hp,hn⟩ (fun _ h => h.1)).ne' hnull

/-- Squeeze the cutoff energy estimate and recover pointwise vanishing on the upper sphere. -/
theorem vanish_of_cutoff_estimate (lambda C : ℝ) (hl : (1/2 : ℝ) ≤ lambda)
    (hu : lambda ≤ (3/2 : ℝ)) (g : Sphere → V) (hc : ContinuousOn g upper)
    (hg : Integrable (fun p => ‖g p‖^2) area)
    (hw : Integrable (fun p => ‖(tau p)⁻¹ • g p‖^2) area)
    (χ : ℝ → ℝ → ℝ) (hm : ∀ e > 0, Measurable (χ e))
    (hχ : ∀ e > 0, ∀ t, χ e t ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ e > 0, ∀ t, 2*e ≤ t → χ e t = 1)
    (hest : ∀ e > 0, (2-lambda*(lambda-1)) * (∫ p, ‖χ e (tau p) • g p‖^2 ∂area) ≤
      4*C^2 * ∫ p in collar e, ‖(tau p)⁻¹ • g p‖^2 ∂area) :
    ∀ p ∈ upper, g p = 0 := by
  have hmLim := (cutoff_mass_limit g hg χ hm hχ hone).const_mul (2-lambda*(lambda-1))
  have hwLim := (hardy_collar_limit _ hw).const_mul (4*C^2)
  have hepos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  have hcmp := le_of_tendsto_of_tendsto hmLim hwLim (hepos.mono hest)
  rw [mul_zero] at hcmp
  have hmass : (∫ p, ‖g p‖^2 ∂area) = 0 := by
    have h := gap_bound lambda hl hu
    have hn := integral_nonneg (μ := area) (fun p : Sphere => sq_nonneg ‖g p‖)
    apply le_antisymm _ hn
    exact le_of_not_gt (fun hpos => (not_lt_of_ge hcmp) (mul_pos (by linarith) hpos))
  apply zero_on_upper g hc
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun p : Sphere => sq_nonneg ‖g p‖) hg).mp hmass] with p hp
  simpa using hp

end Input1CollarLimit

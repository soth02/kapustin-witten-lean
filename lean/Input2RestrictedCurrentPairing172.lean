import Input2CurrentQuadraticL1163
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option autoImplicit false
open MeasureTheory Filter Set KWSeamm280 KWSzaHtail258
open scoped Topology ENNReal InnerProductSpace ComplexInnerProductSpace
namespace Input2RestrictedCurrentPairing172

/-- Zero extension turns a restricted L2 error into the global L2 error of the
zero-extended fields (indicator of a difference; nothing is differentiated). -/
theorem indicator_err {Q : Set X3} (hQ : MeasurableSet Q) (u v : X3 → CValue) :
    eLpNorm (fun x => Q.indicator u x - Q.indicator v x) 2 muX =
      eLpNorm (fun x => u x - v x) 2 (muX.restrict Q) := by
  have hfun : (fun x => Q.indicator u x - Q.indicator v x) =
      Q.indicator (fun x => u x - v x) := by
    funext x
    by_cases hx : x ∈ Q
    · simp [hx]
    · simp [hx]
  rw [hfun, eLpNorm_indicator_eq_eLpNorm_restrict hQ]

/-- Pointwise removal of both indicators from the real part of the weighted
complex pairing: on `Q` they agree, off `Q` the weight vanishes. -/
theorem pointwise_re (Q : Set X3) (A : CValue →L[ℝ] CValue) (h : X3 → ℝ)
    (hoff : ∀ x : X3, x ∉ Q → h x = 0) (u v : X3 → CValue) (x : X3) :
    ((h x : ℂ) * ⟪A (Q.indicator u x),
        (ContinuousLinearMap.id ℝ CValue) (Q.indicator v x)⟫_ℂ).re =
      (⟪A (u x), v x⟫_ℂ).re * h x := by
  by_cases hx : x ∈ Q
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ContinuousLinearMap.id_apply,
      Complex.re_ofReal_mul]
    ring
  · rw [hoff x hx]
    simp

/-- Real integrability transported from the complex weighted pairing. -/
theorem real_integrable (Q : Set X3) (A : CValue →L[ℝ] CValue) (h : X3 → ℝ)
    (hoff : ∀ x : X3, x ∉ Q → h x = 0) (u v : X3 → CValue)
    (hI : Integrable (fun x => (h x : ℂ) * ⟪A (Q.indicator u x),
        (ContinuousLinearMap.id ℝ CValue) (Q.indicator v x)⟫_ℂ) muX) :
    Integrable (fun x => (⟪A (u x), v x⟫_ℂ).re * h x) muX := by
  have h1 := Complex.reCLM.integrable_comp hI
  refine h1.congr (Filter.Eventually.of_forall (fun x => ?_))
  simp only [Complex.reCLM_apply]
  exact pointwise_re Q A h hoff u v x

/-- The real integral is the real part of the complex integral. -/
theorem real_integral (Q : Set X3) (A : CValue →L[ℝ] CValue) (h : X3 → ℝ)
    (hoff : ∀ x : X3, x ∉ Q → h x = 0) (u v : X3 → CValue)
    (hI : Integrable (fun x => (h x : ℂ) * ⟪A (Q.indicator u x),
        (ContinuousLinearMap.id ℝ CValue) (Q.indicator v x)⟫_ℂ) muX) :
    ∫ x, (⟪A (u x), v x⟫_ℂ).re * h x ∂muX =
      (∫ x, (h x : ℂ) * ⟪A (Q.indicator u x),
        (ContinuousLinearMap.id ℝ CValue) (Q.indicator v x)⟫_ℂ ∂muX).re := by
  have h2 := Complex.reCLM.integral_comp_comm hI
  simp only [Complex.reCLM_apply] at h2
  rw [← h2]
  exact integral_congr_ae
    (Filter.Eventually.of_forall (fun x => (pointwise_re Q A h hoff u v x).symm))

theorem strip_pairing_tendsto
  (Q : Set X3) (hQ : MeasurableSet Q)
  (A : CValue →L[ℝ] CValue)
  (h : X3 → ℝ) (hcont : Continuous h) (hcs : HasCompactSupport h)
  (hoff : ∀ x : X3, x ∉ Q → h x = 0)
  (f g : X3 → CValue) (fn gn : ℕ → X3 → CValue)
  (hf : MemLp f 2 (muX.restrict Q))
  (hg : MemLp g 2 (muX.restrict Q))
  (hfn : ∀ n, MemLp (fn n) 2 (muX.restrict Q))
  (hgn : ∀ n, MemLp (gn n) 2 (muX.restrict Q))
  (hfconv : Tendsto (fun n => eLpNorm (fun x => fn n x - f x)
    2 (muX.restrict Q)) atTop (𝓝 (0 : ℝ≥0∞)))
  (hgconv : Tendsto (fun n => eLpNorm (fun x => gn n x - g x)
    2 (muX.restrict Q)) atTop (𝓝 (0 : ℝ≥0∞))) :
  Integrable (fun x => (⟪A (f x), g x⟫_ℂ).re * h x) muX ∧
    (∀ n, Integrable (fun x =>
      (⟪A (fn n x), gn n x⟫_ℂ).re * h x) muX) ∧
    Tendsto (fun n => ∫ x,
      (⟪A (fn n x), gn n x⟫_ℂ).re * h x ∂muX) atTop
      (𝓝 (∫ x, (⟪A (f x), g x⟫_ℂ).re * h x ∂muX)) := by
  obtain ⟨C0, hC0⟩ := hcont.bounded_above_of_compact_support hcs
  have hC : (0 : ℝ) ≤ max C0 0 := le_max_right _ _
  have hbound : ∀ᵐ x ∂muX, |h x| ≤ max C0 0 :=
    Filter.Eventually.of_forall (fun x => by
      have hx := hC0 x
      rw [Real.norm_eq_abs] at hx
      exact hx.trans (le_max_left _ _))
  have hfconv' : Tendsto (fun n => eLpNorm (fun x => Q.indicator (fn n) x - Q.indicator f x)
      2 muX) atTop (𝓝 (0 : ℝ≥0∞)) :=
    hfconv.congr (fun n => (indicator_err hQ (fn n) f).symm)
  have hgconv' : Tendsto (fun n => eLpNorm (fun x => Q.indicator (gn n) x - Q.indicator g x)
      2 muX) atTop (𝓝 (0 : ℝ≥0∞)) :=
    hgconv.congr (fun n => (indicator_err hQ (gn n) g).symm)
  obtain ⟨hI, hIn, hL1⟩ := Input2CurrentQuadraticL1163.weighted_inner_l1_tendsto
    A (ContinuousLinearMap.id ℝ CValue) h hcont.aestronglyMeasurable (max C0 0) hC hbound
    (Q.indicator f) (Q.indicator g)
    (fun n => Q.indicator (fn n)) (fun n => Q.indicator (gn n))
    ((memLp_indicator_iff_restrict hQ).mpr hf) ((memLp_indicator_iff_restrict hQ).mpr hg)
    (fun n => (memLp_indicator_iff_restrict hQ).mpr (hfn n))
    (fun n => (memLp_indicator_iff_restrict hQ).mpr (hgn n))
    hfconv' hgconv'
  have hcx : Tendsto (fun n => ∫ x, (h x : ℂ) * ⟪A (Q.indicator (fn n) x),
        (ContinuousLinearMap.id ℝ CValue) (Q.indicator (gn n) x)⟫_ℂ ∂muX) atTop
      (𝓝 (∫ x, (h x : ℂ) * ⟪A (Q.indicator f x),
        (ContinuousLinearMap.id ℝ CValue) (Q.indicator g x)⟫_ℂ ∂muX)) := by
    refine tendsto_integral_of_L1' _ hI (Filter.Eventually.of_forall hIn) ?_
    refine hL1.congr (fun n => congrArg (fun φ : X3 → ℂ => eLpNorm φ 1 muX) ?_)
    funext x
    simp only [Pi.sub_apply, mul_sub]
  refine ⟨real_integrable Q A h hoff f g hI,
    fun n => real_integrable Q A h hoff (fn n) (gn n) (hIn n), ?_⟩
  have hlim := (Complex.continuous_re.tendsto _).comp hcx
  rw [real_integral Q A h hoff f g hI]
  refine hlim.congr (fun n => ?_)
  exact (real_integral Q A h hoff (fn n) (gn n) (hIn n)).symm

end Input2RestrictedCurrentPairing172

/-
Packet 079, lane B: the SIGNED axial chart transport.

Given an actual `σplus`-integrable sphere function `g` that depends only on the
height coordinate -- literally, `g (w076 hh0 hh1 φ) = f h` at EVERY interior
height and EVERY longitude -- this lane produces the two facts the parent join
needs:

* raw absolute integrability of the profile `f` on `(0,1)` for Lebesgue measure, and
* the signed identity `∫ g ∂σplus = 2π * ∫ h in (0,1), f h`.

No measure equality, normalisation, sign or integrability premise about `f` is
assumed: the `2π` comes from the literal length of the longitude interval
`(-π, π)` through Fubini, and raw L1 of `f` is DERIVED from product
integrability, never assumed.  The transport uses the accepted 078 chart measure
identity `KWHemisphere078.chart_measure078` and the accepted 078 coverage and
null-slice facts; the ambient/subtype passage is an explicit measurable
embedding, not a totalisation.
-/
import HemisphereMeasure078

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWLaneB079

open MeasureTheory Measure Metric Set
open KWPhysPolar KWAngularCarrier KWRot076 KWHemisphere078

/-- The literal longitude rectangle of the accepted 078 chart measure identity. -/
abbrev Rect079 : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi

/-- The sphere is a measurable subset of `E3`, so its inclusion is a measurable embedding. -/
theorem measurableEmbedding_coe079 :
    MeasurableEmbedding ((↑) : sphere (0 : E3) 1 → E3) :=
  MeasurableEmbedding.subtype_coe (Metric.isClosed_sphere).measurableSet

/-- **Axial recognition.**  A height-only sphere function agrees `σplus`-a.e. with the
literal ambient extension `x ↦ f (x 2)`.  The exceptional set is exactly the great
circle `x₁ = 0`, which the accepted 078 lane C proves `σplus`-null. -/
theorem ae_eq_extension079 (g : sphere (0 : E3) 1 → ℝ) (f : ℝ → ℝ)
    (hax : ∀ {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ), g (w076 hh0 hh1 φ) = f h) :
    (fun w : sphere (0 : E3) 1 => f ((w : E3) 2)) =ᵐ[σplus] g := by
  have hmem : ∀ᵐ w ∂σplus, w ∈ Splus := ae_restrict_mem measurableSet_Splus
  have h0 : σplus KWLaneC078.nullSlice078 = 0 := KWLaneC078.sigmaPlus_slice_null078
  have hslice : ∀ᵐ (w : sphere (0 : E3) 1) ∂σplus, (w : E3) 1 ≠ 0 := by
    refine ae_iff.mpr (measure_mono_null ?_ h0)
    intro w hw
    show (w : E3) 1 = 0
    exact not_not.mp hw
  filter_upwards [hmem, hslice] with w hw hne
  obtain ⟨p, hp, hchart⟩ := KWLaneB078.chart_covers078 hw (Or.inr hne)
  have hp' : p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp
  have hcoe : ((w076 hp'.1.1 hp'.1.2 p.2 : sphere (0 : E3) 1) : E3) = (w : E3) := hchart
  have hw076 : (w076 hp'.1.1 hp'.1.2 p.2 : sphere (0 : E3) 1) = w := Subtype.ext hcoe
  have h2 : (w : E3) 2 = p.1 := by rw [← hcoe]; exact KWRot076.w076_two hp'.1.1 hp'.1.2 p.2
  rw [h2, ← hw076]
  exact (hax hp'.1.1 hp'.1.2 p.2).symm

/-- **Packet 079 lane B target.**  Signed transport of an actual axial sphere function
through the accepted hemisphere chart, together with raw profile integrability. -/
theorem axial_transport079 (g : sphere (0 : E3) 1 → ℝ) (f : ℝ → ℝ)
    (hg : Integrable g σplus) (hf : ContinuousOn f (Set.Ioo (0 : ℝ) 1))
    (hax : ∀ {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ), g (w076 hh0 hh1 φ) = f h) :
    MeasureTheory.IntegrableOn f (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume
      ∧ (∫ w : sphere (0 : E3) 1, g w ∂σplus)
          = (2 * Real.pi) * ∫ h in Set.Ioo (0 : ℝ) 1, f h := by
  have hae := ae_eq_extension079 g f hax
  have hemb := measurableEmbedding_coe079
  set G : E3 → ℝ := fun x => f (x 2) with hGdef
  -- 1. the ambient extension is integrable for the push-forward of `σplus`
  have hGcomp : Integrable (fun w : sphere (0 : E3) 1 => G ((w : E3))) σplus :=
    hg.congr hae.symm
  have hGmap : Integrable G (Measure.map (fun w : sphere (0 : E3) 1 => (w : E3)) σplus) := by
    rw [hemb.integrable_map_iff]
    exact hGcomp
  -- 2. transport to the chart parameter rectangle
  have hchartmeas : Measurable (fun p : ℝ × ℝ => nrot076 p.1 p.2) :=
    KWHemisphere078.measurable_chart078
  rw [← KWHemisphere078.chart_measure078] at hGmap
  have hAE : AEStronglyMeasurable G
      (Measure.map (fun p : ℝ × ℝ => nrot076 p.1 p.2)
        ((volume : Measure (ℝ × ℝ)).restrict Rect079)) := hGmap.aestronglyMeasurable
  have hprodint : Integrable (fun p : ℝ × ℝ => f p.1)
      ((volume : Measure (ℝ × ℝ)).restrict Rect079) := by
    have h := (integrable_map_measure hAE hchartmeas.aemeasurable).mp hGmap
    simpa [Function.comp, hGdef, nrot076_two] using h
  -- 3. the signed integral moves to the rectangle
  have hint_rect : (∫ w : sphere (0 : E3) 1, g w ∂σplus)
      = ∫ p in Rect079, f p.1 := by
    have h1 : (∫ w : sphere (0 : E3) 1, g w ∂σplus)
        = ∫ w : sphere (0 : E3) 1, G ((w : E3)) ∂σplus :=
      integral_congr_ae hae.symm
    have h2 : (∫ w : sphere (0 : E3) 1, G ((w : E3)) ∂σplus)
        = ∫ x, G x ∂(Measure.map (fun w : sphere (0 : E3) 1 => (w : E3)) σplus) :=
      (hemb.integral_map G).symm
    have h3 : (∫ x, G x ∂(Measure.map (fun w : sphere (0 : E3) 1 => (w : E3)) σplus))
        = ∫ p, G (nrot076 p.1 p.2) ∂((volume : Measure (ℝ × ℝ)).restrict Rect079) := by
      rw [← KWHemisphere078.chart_measure078]
      exact integral_map hchartmeas.aemeasurable hAE
    rw [h1, h2, h3]
    simp [hGdef, nrot076_two]
  -- 4. Fubini on the rectangle: the `2π` is the literal longitude length
  have hsplit : ((volume : Measure (ℝ × ℝ)).restrict Rect079)
      = ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).prod
          ((volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hprodint' : Integrable (fun p : ℝ × ℝ => f p.1)
      (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [← hsplit]; exact hprodint
  have hlen : (volume : Measure ℝ).real (Set.Ioo (-Real.pi) Real.pi) = 2 * Real.pi := by
    rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  have hfub : (∫ p in Rect079, f p.1) = (2 * Real.pi) * ∫ h in Set.Ioo (0 : ℝ) 1, f h := by
    have harg : IntegrableOn (fun p : ℝ × ℝ => f p.1)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)
        (((volume : Measure ℝ).prod volume)) := by
      show Integrable (fun p : ℝ × ℝ => f p.1)
        ((((volume : Measure ℝ).prod volume)).restrict
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi))
      rw [← Measure.prod_restrict]
      exact hprodint'
    have hset : (∫ p in Rect079, f p.1)
        = ∫ x in Set.Ioo (0 : ℝ) 1, ∫ _y in Set.Ioo (-Real.pi) Real.pi, f x := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod (fun p : ℝ × ℝ => f p.1) harg
    rw [hset]
    simp only [setIntegral_const, hlen, smul_eq_mul]
    rw [← integral_const_mul]
  -- 5. raw absolute integrability of the profile
  have hfmeas : AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) :=
    hf.aestronglyMeasurable measurableSet_Ioo
  have hnormint : Integrable (fun h : ℝ => ‖f h‖)
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := by
    have h := ((integrable_prod_iff hprodint'.aestronglyMeasurable).mp hprodint').2
    have hrw : (fun x : ℝ => ∫ _y in Set.Ioo (-Real.pi) Real.pi, ‖f x‖)
        = fun x : ℝ => (2 * Real.pi) * ‖f x‖ := by
      funext x
      rw [setIntegral_const, hlen, smul_eq_mul]
    rw [hrw] at h
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hfun : ((2 * Real.pi)⁻¹ • fun x : ℝ => (2 * Real.pi) * ‖f x‖)
        = fun x : ℝ => ‖f x‖ := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
    rw [← hfun]
    exact h.smul _
  have hL1 : MeasureTheory.IntegrableOn f (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
    (integrable_norm_iff hfmeas).mp hnormint
  exact ⟨hL1, by rw [hint_rect, hfub]⟩

end KWLaneB079

#print axioms KWLaneB079.axial_transport079

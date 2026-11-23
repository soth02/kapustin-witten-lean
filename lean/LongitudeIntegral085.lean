/-
Packet 085, lane C: the REUSABLE longitude chart rule.

If a `σplus`-integrable sphere function `g` has vanishing longitude integral
`∫ φ in (-π)..π, g (w076 ht0 ht1 φ) = 0` at EVERY interior height `t ∈ (0,1)`,
then its whole hemisphere integral vanishes.

This is NOT the axial case of packet 079 lane B: `g` is allowed to depend
genuinely on the longitude, and the accepted axial theorem
`KWLaneB079.axial_transport079` is never invoked.  What is reused is only the
measure plumbing: the accepted hemisphere chart measure identity
`KWHemisphere078.chart_measure078`, the measurable embedding of the sphere into
`E3`, and Fubini on the literal chart rectangle `(0,1) × (-π, π)`.

Integrability is consumed honestly: the ONLY integrability input is
`Integrable g σplus`, which transports to product integrability on the
rectangle and licenses `setIntegral_prod`.  No slice is assumed integrable:
the inner longitude integral is handled through the Bochner junk-value
convention, under which `∫ φ in (-π)..π, F φ` and `∫ φ in Ioo (-π) π, F φ`
agree for EVERY `F`, integrable or not (`intervalIntegral.integral_of_le`
composed with `integral_Ioc_eq_integral_Ioo`).  Hence the supplied hypothesis
kills the inner integral at every `t ∈ (0,1)` -- pointwise, not merely a.e. --
and the outer integral of the zero function is zero.
-/
import HemisphereMeasure078

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWLongInt085

open MeasureTheory Measure Metric Set
open KWPhysPolar KWAngularCarrier KWRot076 KWHemisphere078

/-- The literal chart rectangle of the accepted 078 chart measure identity. -/
abbrev Rect085 : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi

/-- The sphere is a measurable subset of `E3`, so its inclusion is a measurable embedding. -/
theorem measurableEmbedding_coe085 :
    MeasurableEmbedding ((↑) : sphere (0 : E3) 1 → E3) :=
  MeasurableEmbedding.subtype_coe (Metric.isClosed_sphere).measurableSet

/-- The literal ambient extension of a sphere function by `0` off the sphere.
No structure of `g` is used; this is `Function.extend` along the injective coercion. -/
noncomputable def ext085 (g : sphere (0 : E3) 1 → ℝ) : E3 → ℝ :=
  Function.extend ((↑) : sphere (0 : E3) 1 → E3) g 0

@[simp] theorem ext085_coe (g : sphere (0 : E3) 1 → ℝ) (w : sphere (0 : E3) 1) :
    ext085 g ((w : E3)) = g w :=
  Subtype.coe_injective.extend_apply g 0 w

/-- On the chart the ambient extension is literally the value at the rotated point. -/
theorem ext085_nrot085 (g : sphere (0 : E3) 1 → ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (phi : ℝ) : ext085 g (nrot076 t phi) = g (w076 ht0 ht1 phi) :=
  ext085_coe g (w076 ht0 ht1 phi)

/-- **Unconditional chart transport.**  For any `σplus`-integrable `g`, the hemisphere
integral is the iterated chart integral over `(0,1) × (-π, π)`; no vanishing hypothesis
and no slice integrability are used. -/
theorem chart_transport085 (g : sphere (0 : E3) 1 → ℝ) (hg : Integrable g σplus) :
    Integrable (fun p : ℝ × ℝ => ext085 g (nrot076 p.1 p.2))
        ((volume : Measure (ℝ × ℝ)).restrict Rect085)
      ∧ (∫ w : sphere (0 : E3) 1, g w ∂σplus)
          = ∫ t in Set.Ioo (0 : ℝ) 1, ∫ phi in Set.Ioo (-Real.pi) Real.pi,
              ext085 g (nrot076 t phi) := by
  have hemb := measurableEmbedding_coe085
  have hchartmeas : Measurable (fun p : ℝ × ℝ => nrot076 p.1 p.2) :=
    KWHemisphere078.measurable_chart078
  have hGcomp : Integrable (fun w : sphere (0 : E3) 1 => ext085 g ((w : E3))) σplus := by
    have hfun : (fun w : sphere (0 : E3) 1 => ext085 g ((w : E3))) = g := by
      funext w; exact ext085_coe g w
    rw [hfun]; exact hg
  have hGmap : Integrable (ext085 g)
      (Measure.map (fun w : sphere (0 : E3) 1 => (w : E3)) σplus) := by
    rw [hemb.integrable_map_iff]
    exact hGcomp
  rw [← KWHemisphere078.chart_measure078] at hGmap
  have hAE : AEStronglyMeasurable (ext085 g)
      (Measure.map (fun p : ℝ × ℝ => nrot076 p.1 p.2)
        ((volume : Measure (ℝ × ℝ)).restrict Rect085)) := hGmap.aestronglyMeasurable
  have hprodint : Integrable (fun p : ℝ × ℝ => ext085 g (nrot076 p.1 p.2))
      ((volume : Measure (ℝ × ℝ)).restrict Rect085) := by
    have h := (integrable_map_measure hAE hchartmeas.aemeasurable).mp hGmap
    simpa [Function.comp] using h
  refine ⟨hprodint, ?_⟩
  -- move the hemisphere integral to the rectangle
  have h1 : (∫ w : sphere (0 : E3) 1, g w ∂σplus)
      = ∫ w : sphere (0 : E3) 1, ext085 g ((w : E3)) ∂σplus := by
    refine integral_congr_ae ?_
    filter_upwards with w
    exact (ext085_coe g w).symm
  have h2 : (∫ w : sphere (0 : E3) 1, ext085 g ((w : E3)) ∂σplus)
      = ∫ x, ext085 g x ∂(Measure.map (fun w : sphere (0 : E3) 1 => (w : E3)) σplus) :=
    (hemb.integral_map (ext085 g)).symm
  have h3 : (∫ x, ext085 g x ∂(Measure.map (fun w : sphere (0 : E3) 1 => (w : E3)) σplus))
      = ∫ p in Rect085, ext085 g (nrot076 p.1 p.2) := by
    rw [← KWHemisphere078.chart_measure078]
    exact integral_map hchartmeas.aemeasurable hAE
  -- Fubini on the literal rectangle
  have harg : IntegrableOn (fun p : ℝ × ℝ => ext085 g (nrot076 p.1 p.2)) Rect085
      ((volume : Measure ℝ).prod volume) := by
    show Integrable (fun p : ℝ × ℝ => ext085 g (nrot076 p.1 p.2))
      ((((volume : Measure ℝ).prod volume)).restrict Rect085)
    rw [← Measure.volume_eq_prod]
    exact hprodint
  have h4 : (∫ p in Rect085, ext085 g (nrot076 p.1 p.2))
      = ∫ t in Set.Ioo (0 : ℝ) 1, ∫ phi in Set.Ioo (-Real.pi) Real.pi,
          ext085 g (nrot076 t phi) := by
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod (fun p : ℝ × ℝ => ext085 g (nrot076 p.1 p.2)) harg
  rw [h1, h2, h3, h4]

/-- The longitude window is junk-value insensitive: for EVERY function the interval
integral on `(-π)..π` and the set integral on `Ioo (-π) π` agree, integrable or not. -/
theorem interval_eq_Ioo085 (F : ℝ → ℝ) :
    (∫ phi in (-Real.pi)..Real.pi, F phi) = ∫ phi in Set.Ioo (-Real.pi) Real.pi, F phi := by
  have hle : (-Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle]
  exact integral_Ioc_eq_integral_Ioo

/-- **Packet 085 lane C target: the reusable longitude chart rule.**
An actual `σplus`-integrable sphere function whose longitude integral vanishes at every
interior height has vanishing hemisphere integral.  `g` may depend genuinely on the
longitude; the accepted axial theorem of packet 079 is not used. -/
theorem longitude_zero_implies_sphere_zero085
    (g : sphere (0 : E3) 1 → ℝ) (hg : Integrable g σplus)
    (hz : ∀ {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1),
        (∫ phi in (-Real.pi)..Real.pi, g (KWRot076.w076 ht0 ht1 phi)) = 0) :
    (∫ w : sphere (0 : E3) 1, g w ∂σplus) = 0 := by
  obtain ⟨-, hiter⟩ := chart_transport085 g hg
  rw [hiter]
  have hinner : Set.EqOn
      (fun t : ℝ => ∫ phi in Set.Ioo (-Real.pi) Real.pi, ext085 g (nrot076 t phi))
      (fun _ : ℝ => (0 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have hfun : (fun phi : ℝ => ext085 g (nrot076 t phi))
        = fun phi : ℝ => g (w076 ht.1 ht.2 phi) := by
      funext phi
      exact ext085_nrot085 g ht.1 ht.2 phi
    show (∫ phi in Set.Ioo (-Real.pi) Real.pi, ext085 g (nrot076 t phi)) = 0
    rw [hfun, ← interval_eq_Ioo085 (fun phi : ℝ => g (w076 ht.1 ht.2 phi))]
    exact hz ht.1 ht.2
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  simp

end KWLongInt085

#print axioms KWLongInt085.longitude_zero_implies_sphere_zero085
#print axioms KWLongInt085.chart_transport085

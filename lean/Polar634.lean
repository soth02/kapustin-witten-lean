import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
set_option autoImplicit false
set_option pp.fullNames true in
#check @MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd
set_option pp.fullNames true in
#check @MeasureTheory.integral_fun_norm_addHaar
set_option pp.fullNames true in
#print MeasureTheory.Measure.toSphere
set_option pp.fullNames true in
#print MeasureTheory.Measure.volumeIoiPow

open MeasureTheory Metric Set

namespace Polar634

/-- `finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3`. -/
lemma finrank_E3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp

/-- Inner radial integral against `volumeIoiPow 2` as an ordinary weighted set integral. -/
lemma integral_volumeIoiPow_two (f : ℝ → ℝ) :
    ∫ r : Ioi (0:ℝ), f r ∂(Measure.volumeIoiPow 2) = ∫ r in Ioi (0:ℝ), r ^ 2 * f r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
      ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi (fun a : ℝ => Real.toNNReal (a ^ 2) • f a)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]

/-- **619 PROOF R2, whole-space form.** For integrable real `H` on `ℝ³`,
`∫ H = ∫_{ω ∈ S²} ∫_{r>0} r² H(r ω) dr d(volume.toSphere)`. -/
theorem polar_integral_nonradial (H : EuclideanSpace ℝ (Fin 3) → ℝ) (hH : Integrable H) :
    ∫ y, H y = ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∫ r in Ioi (0:ℝ), r ^ 2 * H (r • (ω : EuclideanSpace ℝ (Fin 3))))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
  have hmp : MeasurePreserving (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap (↑))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have h := (volume : Measure (EuclideanSpace ℝ (Fin 3))).measurePreserving_homeomorphUnitSphereProd
    rwa [finrank_E3] at h
  let G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioi (0:ℝ) → ℝ :=
    fun p => H ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm p)
  have h1 : ∫ y, H y = ∫ x : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _), H x
      ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have h2 : ∫ x : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _), H x
      ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap (↑)) =
      ∫ p, G p ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod
        (Measure.volumeIoiPow 2)) := by
    rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _) G]
    simp only [G, Homeomorph.symm_apply_apply]
  have hGint : Integrable G ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod
      (Measure.volumeIoiPow 2)) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have hc := (integrableOn_iff_comap_subtypeVal (μ := volume)
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 3))).compl).1 hH.integrableOn
    have hfun : G ∘ (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))) =
        H ∘ ((↑) : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _) → _) := by
      funext x
      simp only [G, Function.comp_def, Homeomorph.symm_apply_apply]
    rw [hfun]; exact hc
  rw [h1, h2, integral_prod G hGint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have := integral_volumeIoiPow_two (fun r => H (r • (ω : EuclideanSpace ℝ (Fin 3))))
  simpa [G] using this

/-- Translated form (619 PROOF R2, second sentence). -/
theorem polar_integral_nonradial_translate (H : EuclideanSpace ℝ (Fin 3) → ℝ) (hH : Integrable H)
    (a : EuclideanSpace ℝ (Fin 3)) :
    ∫ y, H y = ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∫ r in Ioi (0:ℝ), r ^ 2 * H (a + r • (ω : EuclideanSpace ℝ (Fin 3))))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
  rw [← integral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) H a]
  exact polar_integral_nonradial (fun y => H (a + y)) (hH.comp_add_left a)

/-- Polar integration over a radial set `‖·‖⁻¹' S`. -/
theorem polar_integral_radialSet (g : EuclideanSpace ℝ (Fin 3) → ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hg : IntegrableOn g (norm ⁻¹' S)) :
    ∫ x in norm ⁻¹' S, g x = ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∫ r in Ioi (0:ℝ) ∩ S, r ^ 2 * g (r • (ω : EuclideanSpace ℝ (Fin 3))))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
  have hm : MeasurableSet (norm ⁻¹' S : Set (EuclideanSpace ℝ (Fin 3))) := measurable_norm hS
  rw [← integral_indicator hm,
    polar_integral_nonradial _ (hg.integrable_indicator hm)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [← setIntegral_indicator hS]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hn : ‖r • (ω : EuclideanSpace ℝ (Fin 3))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  by_cases hrS : r ∈ S
  · have : r • (ω : EuclideanSpace ℝ (Fin 3)) ∈ (norm ⁻¹' S) := by simp [hn, hrS]
    simp [indicator_of_mem this, indicator_of_mem hrS]
  · have : r • (ω : EuclideanSpace ℝ (Fin 3)) ∉ (norm ⁻¹' S) := by simp [hn, hrS]
    simp [indicator_of_not_mem this, indicator_of_not_mem hrS]

/-- Translated radial-set form (shells centred at `a`, for 619 R4's inner shell `eps < ‖y - x‖ < 2 eps`). -/
theorem polar_integral_radialSet_translate (g : EuclideanSpace ℝ (Fin 3) → ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (a : EuclideanSpace ℝ (Fin 3))
    (hg : IntegrableOn g ((fun x => ‖x - a‖) ⁻¹' S)) :
    ∫ x in (fun x => ‖x - a‖) ⁻¹' S, g x = ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∫ r in Ioi (0:ℝ) ∩ S, r ^ 2 * g (a + r • (ω : EuclideanSpace ℝ (Fin 3))))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
  have hT : MeasurableSet ((fun x => ‖x - a‖) ⁻¹' S : Set (EuclideanSpace ℝ (Fin 3))) :=
    ((measurable_id.sub_const a).norm) hS
  have hm : MeasurableSet (norm ⁻¹' S : Set (EuclideanSpace ℝ (Fin 3))) := measurable_norm hS
  have hind : (fun y => ((fun x => ‖x - a‖) ⁻¹' S).indicator g (a + y)) =
      (norm ⁻¹' S).indicator (fun y => g (a + y)) := by
    funext y
    by_cases hy : ‖y‖ ∈ S
    · have h1 : a + y ∈ ((fun x => ‖x - a‖) ⁻¹' S) := by simpa using hy
      have h2 : y ∈ (norm ⁻¹' S : Set (EuclideanSpace ℝ (Fin 3))) := hy
      rw [indicator_of_mem h1, indicator_of_mem h2]
    · have h1 : a + y ∉ ((fun x => ‖x - a‖) ⁻¹' S) := by simpa using hy
      have h2 : y ∉ (norm ⁻¹' S : Set (EuclideanSpace ℝ (Fin 3))) := hy
      rw [indicator_of_not_mem h1, indicator_of_not_mem h2]
  have hgi : IntegrableOn (fun y => g (a + y)) (norm ⁻¹' S) := by
    have := (hg.integrable_indicator hT).comp_add_left a
    rw [hind] at this
    exact (integrable_indicator_iff hm).1 this
  rw [← integral_indicator hT,
    ← integral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) _ a, hind,
    integral_indicator hm, polar_integral_radialSet (fun y => g (a + y)) S hS hgi]

/-- **Card form: the unit ball.** -/
theorem polar_integral_nonradial_ball (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hg : IntegrableOn g (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, g x =
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∫ r in Ioo (0:ℝ) 1, r ^ 2 * g (r • (ω : EuclideanSpace ℝ (Fin 3))))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
  have hb : (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = norm ⁻¹' Iio 1 := by
    ext x; simp
  rw [hb] at hg ⊢
  rw [polar_integral_radialSet g _ measurableSet_Iio hg, Ioi_inter_Iio]

/-- **Annulus corollary** `ε < ‖x‖ < 1` (used by 619 R3/R4). -/
theorem polar_integral_nonradial_annulus (g : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hg : IntegrableOn g {x : EuclideanSpace ℝ (Fin 3) | ε < ‖x‖ ∧ ‖x‖ < 1}) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 3) | ε < ‖x‖ ∧ ‖x‖ < 1}, g x =
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∫ r in Ioo ε 1, r ^ 2 * g (r • (ω : EuclideanSpace ℝ (Fin 3))))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
  have hb : {x : EuclideanSpace ℝ (Fin 3) | ε < ‖x‖ ∧ ‖x‖ < 1} = norm ⁻¹' Ioo ε 1 := by
    ext x; simp
  have hI : Ioi (0:ℝ) ∩ Ioo ε 1 = Ioo ε 1 := by
    ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]; constructor
    · rintro ⟨-, h⟩; exact h
    · rintro h; exact ⟨lt_of_le_of_lt hε h.1, h⟩
  rw [hb] at hg ⊢
  rw [polar_integral_radialSet g _ measurableSet_Ioo hg, hI]

/-- First-test consistency lemma: the radial special case of `polar_integral_nonradial`
agrees with Mathlib's `integral_fun_norm_addHaar` (dim 3). -/
theorem radial_consistency (f : ℝ → ℝ)
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin 3) => f ‖x‖)) :
    (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∫ r in Ioi (0:ℝ), r ^ 2 * f ‖r • (ω : EuclideanSpace ℝ (Fin 3))‖)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)) =
      3 • (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1) •
        ∫ y in Ioi (0:ℝ), y ^ 2 • f y := by
  rw [← polar_integral_nonradial _ hf]
  have h := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3))) f
  rw [finrank_E3] at h
  simpa using h

end Polar634

#print axioms Polar634.polar_integral_nonradial
#print axioms Polar634.polar_integral_nonradial_translate
#print axioms Polar634.polar_integral_nonradial_ball
#print axioms Polar634.polar_integral_nonradial_annulus
#print axioms Polar634.radial_consistency
#print axioms Polar634.polar_integral_radialSet_translate
#print axioms Polar634.polar_integral_radialSet
#print axioms Polar634.integral_volumeIoiPow_two

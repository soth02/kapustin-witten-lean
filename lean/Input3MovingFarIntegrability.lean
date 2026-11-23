import Input3EntireFarMoment
open MeasureTheory KWTargetPerturbation Input3PhysicalKernel Input3Shell
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
namespace Input3MovingFarIntegrability

theorem pairs {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (p p' : Point), p∈KWMW272.Slab → p'∈KWMW272.Slab →
      Integrable (fun q => ‖far ζ i p q-far ζ i p' q‖) sourceMeasure ∧
      (∫ q, ‖far ζ i p q-far ζ i p' q‖ ∂sourceMeasure)≤2*B := by
  obtain ⟨B,hB,H⟩ := Input3EntireFarMoment.first hζ
  refine ⟨B,hB,?_⟩
  intro i p p' hp hp'
  have hm (x : Point) : Measurable (far ζ i x) := (measurable_const.sub (hζ.1.continuous.measurable.comp ((Input3FarCutoff.continuous_radius x).measurable.div_const _))).smul (Input3ExteriorPhysical.measurable i x)
  obtain ⟨h1,b1⟩ := H i p hp
  obtain ⟨h2,b2⟩ := H i p' hp'
  have hle (q : Point) := norm_sub_le (far ζ i p q) (far ζ i p' q)
  have hi : Integrable (fun q => ‖far ζ i p q-far ζ i p' q‖) sourceMeasure := (h1.add h2).mono'
    ((hm p).sub (hm p')).norm.aestronglyMeasurable (Filter.Eventually.of_forall (fun q => by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hle q))
  refine ⟨hi,(integral_mono hi (h1.add h2) hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add h1 h2]
  linarith

end Input3MovingFarIntegrability

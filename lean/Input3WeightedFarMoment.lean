import Input3WeightedFarCollars
import Input3EntireFarMoment
open MeasureTheory Set Filter KWTargetPerturbation Input3PhysicalKernel Input3ExteriorSource
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3WeightedFar

/-- Uniform first far moment of the actual physical kernel for each height weight in the
open indicial interval. The constant is shared by all five rows and all evaluation points. -/
theorem first {μ : ℝ} (hm : -1<μ) (hm' : μ<1) {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (p : Point), p∈KWMW272.Slab →
    let F := fun q => weight μ (p 3) (q 3)*‖Input3Shell.far ζ i p q‖
    Integrable F sourceMeasure ∧ (∫ q, F q ∂sourceMeasure) ≤ B := by
  obtain ⟨C,hC,H⟩ := exterior hm hm'
  obtain ⟨D,hD,H'⟩ := Input3EntireFarMoment.comparable hζ
  refine ⟨C+2*D,by positivity,?_⟩
  intro i p hp F
  let A := collars p
  have hA : MeasurableSet A := collar_measurable p
  let G := fun q => ‖Input3Shell.far ζ i p q‖
  obtain ⟨hex,bex⟩ := H ζ hζ i p hp
  obtain ⟨hc,bc⟩ := H' i p hp
  change IntegrableOn F A sourceMeasure at hex
  have hfar : Measurable (Input3Shell.far ζ i p) :=
    (measurable_const.sub (hζ.1.continuous.measurable.comp ((Input3FarCutoff.continuous_radius p).measurable.div_const _))).smul (Input3ExteriorPhysical.measurable i p)
  have hf : Measurable F := (measurable_weight μ (p 3)).mul hfar.norm
  have hn (q : Point) : 0 ≤ F q :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg (le_max_right ..) hp.1.le) _) (norm_nonneg _)
  have hb : ∀ᵐ q ∂sourceMeasure.restrict Aᶜ, F q ≤ 2*G q := by
    filter_upwards [ae_restrict_mem (μ:=sourceMeasure) hA.compl] with q hq
    have hh : ¬(2*q 3≤p 3 ∨ 2*p 3≤q 3) := hq
    have hs : 0<q 3 := by
      by_contra! hz
      exact hh (Or.inl (by linarith [hp.1]))
    exact mul_le_mul_of_nonneg_right (comparable_weight hp.1 hs hm hm' hh) (norm_nonneg _)
  have hiG : IntegrableOn (fun q => 2*G q) Aᶜ sourceMeasure := hc.const_mul 2
  have hiC : IntegrableOn F Aᶜ sourceMeasure := hiG.mono' hf.aestronglyMeasurable
    (hb.mono (fun q h => by rwa [Real.norm_eq_abs,abs_of_nonneg (hn q)]))
  have hi : Integrable F sourceMeasure :=
    integrableOn_univ.mp (by simpa only [union_compl_self] using hex.union hiC)
  refine ⟨hi,?_⟩
  have hbound := integral_mono_ae hiC hiG hb
  rw [integral_const_mul] at hbound
  rw [←integral_add_compl hA hi]
  change (∫ q in A, F q ∂sourceMeasure) + (∫ q in Aᶜ, F q ∂sourceMeasure) ≤ _
  linarith only [bex,hbound,bc]

end Input3WeightedFar

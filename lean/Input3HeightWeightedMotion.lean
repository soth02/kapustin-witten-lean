import Input3WeightedCollarMovement
import Input3EntireFarMoments
open MWLitSmoothCutoffAdmissibility1197 KWTargetPerturbation Input3PhysicalKernel Input3Shell
open MeasureTheory Set Filter Input3ExteriorSource Input3WeightedFar
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedFar

theorem linear_to_holder {d : ℝ} (h : 0≤d) (h1 : d≤1) : d≤d^(1/3:ℝ) := by
  rcases h.eq_or_lt with rfl | hp
  · norm_num
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp h1 (show (1/3:ℝ)≤1 by norm_num)

theorem frozen_motion {μ : ℝ} (hm : -1<μ) (hm' : μ<1) {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (p p' : Point), p∈KWMW272.Slab → p'∈KWMW272.Slab →
    0<rT p p' → rT p p'≤p 3/2048 →
    let F := fun q => weight μ (p 3) (q 3)*‖far ζ i p q-far ζ i p' q‖
    Integrable F sourceMeasure ∧ (∫ q, F q ∂sourceMeasure) ≤ C*(rT p p'/p 3)^(1/3:ℝ) := by
  obtain ⟨C,hC,H⟩ := Input3WeightedCollarMovement.exterior hm hm' hζ
  obtain ⟨D,hD,H'⟩ := Input3EntireFarMoments.far_moments hζ
  refine ⟨C+2*D,by positivity,?_⟩
  intro i p p' hp hp' hδ hc F
  let A := collars p
  let d := rT p p'/p 3
  have hd : 0<d := div_pos hδ hp.1
  have hd1 : d≤1 := (div_le_one hp.1).mpr (by linarith [hp.1])
  have hA : MeasurableSet A := collar_measurable p
  let G := fun q => ‖far ζ i p q-far ζ i p' q‖
  obtain ⟨hex,bex⟩ := H i p p' hp hp' hδ hc
  obtain ⟨hiG,bG⟩ := (H' i p hp).2 p' hp' hδ (by linarith [hp.1])
  have hfar (u : Point) : Measurable (far ζ i u) :=
    (measurable_const.sub (hζ.1.continuous.measurable.comp ((Input3FarCutoff.continuous_radius u).measurable.div_const _))).smul (Input3ExteriorPhysical.measurable i u)
  have hf : Measurable F := (measurable_weight μ (p 3)).mul ((hfar p).sub (hfar p')).norm
  have hn (q : Point) : 0 ≤ F q := mul_nonneg (Real.rpow_nonneg (div_nonneg (le_max_right ..) hp.1.le) _) (norm_nonneg _)
  have hb : ∀ᵐ q ∂sourceMeasure.restrict Aᶜ, F q ≤ 2*G q := by
    filter_upwards [ae_restrict_mem (μ:=sourceMeasure) hA.compl] with q hq
    have hh : ¬(2*q 3≤p 3 ∨ 2*p 3≤q 3) := hq
    have hs : 0<q 3 := by
      by_contra! hz
      exact hh (Or.inl (by linarith [hp.1]))
    exact mul_le_mul_of_nonneg_right (comparable_weight hp.1 hs hm hm' hh) (norm_nonneg _)
  have hi2 : Integrable (fun q => 2*G q) sourceMeasure := hiG.const_mul 2
  have hiC : IntegrableOn F Aᶜ sourceMeasure := hi2.integrableOn.mono' hf.aestronglyMeasurable
    (hb.mono (fun q h => by rwa [Real.norm_eq_abs,abs_of_nonneg (hn q)]))
  change IntegrableOn F A sourceMeasure at hex
  have hi : Integrable F sourceMeasure :=
    integrableOn_univ.mp (by simpa only [union_compl_self] using hex.union hiC)
  refine ⟨hi,?_⟩
  have hbound := (integral_mono_ae hiC hi2.integrableOn hb).trans
    (setIntegral_le_integral hi2 (Eventually.of_forall (fun q => mul_nonneg (by norm_num) (norm_nonneg _))))
  rw [integral_const_mul] at hbound
  rw [←integral_add_compl hA hi]
  exact (add_le_add (bex.trans (mul_le_mul_of_nonneg_left (linear_to_holder hd.le hd1) hC.le))
    (hbound.trans (mul_le_mul_of_nonneg_left bG (by norm_num)))).trans_eq (by ring)

end Input3OneSidedFar
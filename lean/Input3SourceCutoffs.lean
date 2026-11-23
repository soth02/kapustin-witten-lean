import Input3SourceAction
import MWLitSmoothCutoffAdmissibility1197
import MWLitSpectralMassBounds155
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open KWTargetPerturbation MeasureTheory Filter Set Input3PhysicalKernel MWLitSmoothCutoffAdmissibility1197
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3SourceCutoffs

theorem measurable_wrap : Measurable (toIocMod (by norm_num : (0:ℝ)<6) (-3)) := by
  have hd : Measurable (toIocDiv (by norm_num : (0:ℝ)<6) (-3)) := by
    apply measurable_to_countable'
    intro n
    have he : toIocDiv (by norm_num : (0:ℝ)<6) (-3) ⁻¹' {n} =
        (fun x : ℝ => x - n • (6:ℝ)) ⁻¹' Ioc (-3) (-3+6) := by
      ext x
      change toIocDiv _ (-3) x = n ↔ x - n • (6:ℝ) ∈ Ioc (-3) (-3+6)
      constructor
      · rintro rfl; exact sub_toIocDiv_zsmul_mem_Ioc _ _ _
      · exact toIocDiv_eq_of_sub_zsmul_mem_Ioc _
    rw [he]
    exact measurableSet_Ioc.preimage (measurable_id.sub_const _)
  exact measurable_id.sub (by simpa only [zsmul_eq_mul] using ((((measurable_of_countable (f := fun v : ℤ => (v:ℝ))).comp hd)).mul_const (6:ℝ)))

theorem measurable_radius (p : Point) : Measurable (rT p) := by
  unfold rT
  apply Real.continuous_sqrt.measurable.comp
  apply Measurable.add
  · apply Finset.measurable_sum
    intro j hj
    have hm : Measurable (fun q : Point => p j.castSucc - q j.castSucc) := measurable_const.sub (measurable_pi_apply j.castSucc)
    exact (continuous_abs.measurable.comp (measurable_wrap.comp hm)).pow_const 2
  · exact (measurable_const.sub (measurable_pi_apply (3 : Fin 4))).pow_const 2

def mass (i : Fin 5) (p : Point) := MWLitSpectralMassBounds155.massRow
  MWLitFibreSpectralProjectors149.E149 i (p 3)

def action (i : Fin 5) (h : Point → KWFmu370.St) (p : Point) :=
  mass i p (h p) + ∫ q, psi i h p q ∂sourceMeasure

theorem cutoff_norm {θ : ℝ → ℝ} (hθ : θ ∈ ThetaSmooth1197) (t : ℝ) (v : KWFmu370.St) :
    ‖θ t • v‖ ≤ ‖v‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hθ.2.1 t).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hθ.2.1 t).2

/-- Height truncation may be removed first with the radial cutoff kept fixed. -/
theorem eta_first (i : Fin 5) (h : Point → KWFmu370.St) (p : Point) {θ : ℝ → ℝ}
    (hθ : θ ∈ ThetaSmooth1197) (ε : ℝ) (hI : Integrable (psi i h p) sourceMeasure) :
    Tendsto (fun η : ℝ => ∫ q, (Ioo η (4-η)).indicator (fun _ => (1:ℝ)) (q 3) •
      θ (rT p q / ε) • psi i h p q ∂sourceMeasure) (𝓝[>] 0)
      (𝓝 (∫ q, θ (rT p q / ε) • psi i h p q ∂sourceMeasure)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖psi i h p q‖) ?_ ?_ hI.norm ?_
  · exact Eventually.of_forall fun η =>
      ((measurable_const.indicator measurableSet_Ioo).comp (measurable_pi_apply (3:Fin 4))).aestronglyMeasurable.smul
        (((hθ.1.continuous.measurable.comp ((measurable_radius p).div_const ε)).aestronglyMeasurable).smul hI.aestronglyMeasurable)
  · exact Eventually.of_forall fun η => Eventually.of_forall fun q => by
      by_cases hq : q 3 ∈ Ioo η (4-η)
      · simpa only [indicator_of_mem hq,one_smul] using cutoff_norm hθ (rT p q / ε) (psi i h p q)
      · simp [Set.indicator,hq]
  · refine Eventually.of_forall fun q => ?_
    by_cases hg : Guard p q
    · have hlo : 0 < q 3 := hg.2.1.1
      have hhi : 0 < 4 - q 3 := sub_pos.mpr hg.2.1.2
      apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_lt_nhds hlo).filter_mono nhdsWithin_le_nhds,
        (eventually_lt_nhds hhi).filter_mono nhdsWithin_le_nhds] with η h₁ h₂
      have hm : q 3 ∈ Ioo η (4-η) := ⟨h₁,by linarith⟩
      simp only [indicator_of_mem hm,one_smul]
    · simp [psi,offGuard _ _ _ hg,tendsto_const_nhds]

/-- With height truncation already removed, the radial cutoff tends to the subtracted
part of the original mass-plus-integral action against dz ds/s. -/
theorem eps_second (i : Fin 5) (h : Point → KWFmu370.St) (p : Point) {θ : ℝ → ℝ}
    (hθ : θ ∈ ThetaSmooth1197) (hI : Integrable (psi i h p) sourceMeasure) :
    Tendsto (fun ε : ℝ => ∫ q, θ (rT p q / ε) • psi i h p q ∂sourceMeasure) (𝓝[>] 0)
      (𝓝 (action i h p - mass i p (h p))) := by
  rw [action,add_sub_cancel_left]
  refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖psi i h p q‖) ?_ ?_ hI.norm ?_
  · exact Eventually.of_forall fun ε =>
      ((hθ.1.continuous.measurable.comp ((measurable_radius p).div_const ε)).aestronglyMeasurable).smul hI.aestronglyMeasurable
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun q => cutoff_norm hθ _ _
  · refine Eventually.of_forall fun q => ?_
    by_cases hg : Guard p q
    · have hr : 0 < rT p q := lt_of_le_of_ne (Real.sqrt_nonneg _) hg.2.2.symm
      apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_lt_nhds (half_pos hr)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with ε h₁ h₂
      have he : 0 < ε := h₂
      have htwo : 2 ≤ rT p q / ε := (le_div_iff₀ he).2 (by linarith)
      rw [hθ.2.2.2 _ htwo,one_smul]
    · simp [psi,offGuard _ _ _ hg,tendsto_const_nhds]

end Input3SourceCutoffs

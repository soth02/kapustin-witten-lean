import Input3ComparablePhysical
import Input3ComparableHeights
import Input3SourceMajorant
import Input3ExteriorSource
open MeasureTheory Set Filter KWTargetPerturbation Input3PhysicalKernel Input3SourceModes Input3HolderRadial Input3SourceBand
open CubeOrthogonality1160 MWLitSmoothCutoffAdmissibility1197 Input3ExteriorSource
set_option autoImplicit false
noncomputable section
namespace Input3EntireFarMoment

theorem comparable {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ B : ℝ, 0<B ∧ ∀ i : Fin 5, ∀ p : Point, p∈KWMW272.Slab →
      IntegrableOn (fun q => ‖Input3Shell.far ζ i p q‖) (collars p)ᶜ sourceMeasure ∧
      (∫ q in (collars p)ᶜ, ‖Input3Shell.far ζ i p q‖ ∂sourceMeasure)≤B := by
  obtain ⟨C,hC,H⟩ := Input3ComparablePhysical.whole_cube hζ
  refine ⟨12*C,by positivity,?_⟩
  intro i p hp
  let y := p 3
  have hy : 0<y := hp.1
  let A := (collars p)ᶜ
  have hA : MeasurableSet A := (collar_measurable p).compl
  let f := A.indicator (fun q => ‖Input3Shell.far ζ i p q‖)
  have hfar : Measurable (Input3Shell.far ζ i p) := (measurable_const.sub (hζ.1.continuous.measurable.comp ((Input3FarCutoff.continuous_radius p).measurable.div_const _))).smul (Input3ExteriorPhysical.measurable i p)
  have hf : Measurable f := hfar.norm.indicator hA
  obtain ⟨hG,hGv⟩ := Input3ComparableHeights.mass (C:=C) hy
  have hm := Input3SourceMajorant.bound f hf (fun q => indicator_nonneg (fun _ _ => norm_nonneg _) q)
    (Input3ComparableHeights.major C y) hG (Input3ComparableHeights.major_nonneg hC.le hy)
  have hs : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 4), IntegrableOn (fun r => f (pt r s)) Dcell ∧
      s⁻¹*(∫ r in Dcell, f (pt r s))≤Input3ComparableHeights.major C y s := by
    have hn : ∀ᵐ s : ℝ, s≠y := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,ae_restrict_of_ae hn] with s hs hne
    have hs0 := hs.1
    have hN : p 3≠s := Ne.symm hne
    by_cases hc : 2*s≤y ∨ 2*y≤s
    · have hz (r : Space) : f (pt r s)=0 := indicator_of_not_mem (show pt r s∉A from fun h => h (by simpa only [collars,mem_setOf_eq,pt_height,y] using hc)) _
      simp only [hz,integrableOn_zero,integral_zero,mul_zero,true_and]
      exact Input3ComparableHeights.major_nonneg hC.le hy s
    · have hcomp : max y s≤2*min y s := by push_neg at hc; rcases le_total y s with h|h <;> simp [max_eq_left h,max_eq_right h,min_eq_left h,min_eq_right h] <;> linarith
      have hfe (r : Space) : f (pt r s)=‖Input3Shell.far ζ i p (pt r s)‖ :=
        indicator_of_mem (show pt r s∈A from fun h => hc (by simpa only [collars,mem_setOf_eq,pt_height,y] using h)) _
      have hm' := H i p hp s hs.1 hs.2 hcomp hN
      simp only [hfe]
      refine ⟨?_,(mul_le_mul_of_nonneg_left hm' (inv_nonneg.mpr hs.1.le)).trans (Input3ComparableHeights.dominates hC.le hy hs.1 hN hcomp)⟩
      have hguard (r : Space) : Guard p (pt r s) :=
        ⟨hp,(pt_slab _ _).mpr hs,(guard_iff _ _).mpr (Or.inr (by simpa only [pt_height] using hN))⟩
      have hpt : Continuous (fun r : Space => pt r s) := continuous_pt.comp (continuous_const.prodMk continuous_id)
      have hphys : Continuous (fun r : Space => physical i p (pt r s)) := continuous_iff_continuousOn_univ.mpr
        ((Input3PhysicalKernel.continuousOn i).comp (continuous_const.prodMk hpt).continuousOn (fun r _ => hguard r))
      unfold IntegrableOn
      rw [←cube_eq_Dcell]
      exact integrableOn_Q_of_continuous 3 ((continuous_const.sub (hζ.1.continuous.comp (((Input3FarCutoff.continuous_radius p).comp hpt).div_const _))).smul hphys).norm
  obtain ⟨hi,hb⟩ := hm hs
  refine ⟨(integrable_indicator_iff hA).mp hi,?_⟩
  rw [←integral_indicator hA]
  exact hb.trans_eq hGv

/-- First full far-moment clause of 920 at the original quantifiers. -/
theorem first {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ B : ℝ, 0<B ∧ ∀ i : Fin 5, ∀ p : Point, p∈KWMW272.Slab →
      Integrable (fun q => ‖Input3Shell.far ζ i p q‖) sourceMeasure ∧
      (∫ q, ‖Input3Shell.far ζ i p q‖ ∂sourceMeasure)≤B := by
  obtain ⟨A,hA,HA⟩ := comparable hζ
  obtain ⟨C,hC,HC⟩ := Input3ExteriorSource.far_moment
  refine ⟨A+C,by positivity,?_⟩
  intro i p hp
  obtain ⟨h1,b1⟩ := HA i p hp
  obtain ⟨h2,b2⟩ := HC ζ hζ.2.2.2 i p hp
  have hi : Integrable (fun q => ‖Input3Shell.far ζ i p q‖) sourceMeasure :=
    (integrableOn_univ.mp (by simpa only [union_compl_self] using h2.union h1))
  refine ⟨hi,?_⟩
  rw [←integral_add_compl (collar_measurable p) hi]
  linarith only [b1,b2]

end Input3EntireFarMoment

import Input3WeightedHeights

open MeasureTheory Set Filter KWTargetPerturbation Input3PhysicalKernel Input3SourceModes Input3HolderRadial
open CubeOrthogonality1160 MWLitSmoothCutoffAdmissibility1197 Input3ExteriorSource
set_option autoImplicit false
noncomputable section
namespace Input3WeightedFar

noncomputable def weight (μ y s : ℝ) := (max s 0 / y)^μ

theorem measurable_weight (μ y : ℝ) : Measurable (fun p : Point => weight μ y (p 3)) := by
  apply Measurable.pow_const
  exact ((show Measurable (fun p : Point => p 3) from measurable_pi_apply (3:Fin 4)).max measurable_const).div_const y

theorem comparable_weight {μ y s : ℝ} (hy : 0<y) (hs : 0<s) (hm : -1<μ) (hm' : μ<1)
    (h : ¬(2*s≤y ∨ 2*y≤s)) : weight μ y s ≤ 2 := by
  push_neg at h
  rw [weight,max_eq_left hs.le]
  let t := s/y
  have h0 : 0<t := div_pos hs hy
  have hhalf : 1/2 ≤ t := (le_div_iff₀ hy).mpr (by linarith [h.1])
  have h2 : t≤2 := (div_le_iff₀ hy).mpr h.2.le
  by_cases ht : 1≤t
  · exact (Real.rpow_le_rpow_of_exponent_le ht hm'.le).trans (by simpa only [Real.rpow_one] using h2)
  · apply (Real.rpow_le_rpow_of_exponent_ge h0 (lt_of_not_ge ht).le hm.le).trans
    rw [Real.rpow_neg_one,←one_div]; exact (div_le_iff₀ h0).mpr (by linarith)

theorem exterior {μ : ℝ} (hm : -1<μ) (hm' : μ<1) : ∃ B : ℝ, 0<B ∧
    ∀ (ζ : ℝ → ℝ), ZetaAdmSmooth1197 ζ → ∀ (i : Fin 5) (p : Point), p∈KWMW272.Slab →
    let F := fun q => weight μ (p 3) (q 3)*‖Input3Shell.far ζ i p q‖
    IntegrableOn F (collars p) sourceMeasure ∧ (∫ q in collars p, F q ∂sourceMeasure) ≤ B := by
  obtain ⟨C,hC,H⟩ := Input3ExteriorPhysical.whole_cube
  refine ⟨C/(1+μ)+C/(1-μ),add_pos (div_pos hC (by linarith)) (div_pos hC (by linarith)),?_⟩
  intro ζ hζ i p hp F
  let y := p 3
  have hy : 0<y := hp.1
  let A := collars p
  have hA := collar_measurable p
  let f := A.indicator F
  have hfar : Measurable (Input3Shell.far ζ i p) :=
    (measurable_const.sub (hζ.1.continuous.measurable.comp ((Input3FarCutoff.continuous_radius p).measurable.div_const _))).smul (Input3ExteriorPhysical.measurable i p)
  have hf : Measurable f := ((measurable_weight μ y).mul hfar.norm).indicator hA
  have wpos (s : ℝ) : 0 ≤ weight μ y s := Real.rpow_nonneg (div_nonneg (le_max_right ..) hy.le) _
  obtain ⟨hG,hv⟩ := Input3WeightedHeights.integral (C:=C) hm hm' hy
  have h := Input3SourceMajorant.bound f hf (fun q => indicator_nonneg (fun z _ => mul_nonneg (wpos _) (norm_nonneg _)) q)
    _ hG (Input3WeightedHeights.nonnegative hC.le hy)
  have hs : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 4), IntegrableOn (fun z => f (pt z s)) Dcell ∧
      s⁻¹*(∫ r in Dcell, f (pt r s)) ≤ Input3WeightedHeights.major μ C y s := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs
    by_cases hc : 2*s≤y ∨ 2*y≤s
    · have hn : p 3≠s := by rcases hc with h|h <;> change _ ≤ _ at h <;> dsimp [y] at * <;> linarith [hp.1,hs.1]
      have hh (r : Space) : pt r s ∈ A := by simpa only [A,collars,mem_setOf_eq,pt_height,y] using hc
      have he (r : Space) : f (pt r s)=(s/y)^μ*‖physical i p (pt r s)‖ := by
        rw [show f (pt r s)=F (pt r s) from indicator_of_mem (hh r) _]
        change (max s 0 / y)^μ * ‖Input3Shell.far ζ i p (pt r s)‖ = _
        rw [max_eq_left hs.1.le,Input3Shell.far,Input3UniformFarCore.far_eq ζ hζ.2.2.2 p _ hp.1 (hh r) i]
      simp only [he]
      have hguard (r : Space) : Guard p (pt r s) :=
        ⟨hp,(pt_slab _ _).mpr hs,(guard_iff _ _).mpr (Or.inr (by simpa only [pt_height] using hn))⟩
      have hpt : Continuous (fun r : Space => pt r s) := Input3SourceBand.continuous_pt.comp (continuous_const.prodMk continuous_id)
      have hphys : Continuous (fun r : Space => physical i p (pt r s)) :=
        continuous_iff_continuousOn_univ.mpr ((Input3PhysicalKernel.continuousOn i).comp
          (continuous_const.prodMk hpt).continuousOn (fun r _ => hguard r))
      refine ⟨?_,?_⟩
      · unfold IntegrableOn; rw [← cube_eq_Dcell]
        exact integrableOn_Q_of_continuous 3 (continuous_const.mul hphys.norm)
      · rw [integral_const_mul,←Input3WeightedHeights.exact_weight hy hs.1]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H i p hp s hs.1 hs.2 hc)
          (Real.rpow_nonneg (div_nonneg hs.1.le hy.le) μ)) (inv_nonneg.mpr hs.1.le)
    · have he (r : Space) : f (pt r s)=0 :=
        indicator_of_not_mem (show pt r s∉A from fun h => hc (by simpa only [A,collars,mem_setOf_eq,pt_height,y] using h)) _
      simp only [he,integrableOn_zero,integral_zero,mul_zero,true_and]
      exact Input3WeightedHeights.nonnegative hC.le hy s
  obtain ⟨hi,hb⟩ := h hs
  refine ⟨(integrable_indicator_iff hA).mp hi,?_⟩
  rw [←integral_indicator hA]; exact hb.trans_eq hv

end Input3WeightedFar

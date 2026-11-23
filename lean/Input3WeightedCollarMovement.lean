import Input3ExteriorMoveSlice
open MeasureTheory Set Filter KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3SourceModes Input3SourceBand Input3HolderRadial Input3ExteriorSource
open MWLitSmoothCutoffAdmissibility1197 Input3WeightedFar
set_option autoImplicit false
noncomputable section
namespace Input3WeightedCollarMovement

theorem exterior {μ : ℝ} (hm : -1<μ) (hm' : μ<1) {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (p p' : Point), p∈KWMW272.Slab → p'∈KWMW272.Slab →
    0<rT p p' → rT p p'≤p 3/2048 →
    let F := fun q => weight μ (p 3) (q 3)*‖far ζ i p q-far ζ i p' q‖
    IntegrableOn F (collars p) sourceMeasure ∧
    (∫ q in collars p,F q ∂sourceMeasure)≤B*(rT p p'/p 3) := by
  obtain ⟨C,hC,H⟩ := Input3ExteriorMove.complete hζ
  refine ⟨C/(1+μ)+C/(1-μ),add_pos (div_pos hC (by linarith)) (div_pos hC (by linarith)),?_⟩
  intro i p p' hp hp' hd hsmall F
  let y := p 3
  let d := rT p p'
  let A := C*(d/y)
  have hy : 0<y := hp.1
  have hA : 0<A := mul_pos hC (div_pos hd hy)
  let f := (collars p).indicator F
  have hfar (x : Point) : Measurable (far ζ i x) := (measurable_const.sub (hζ.1.continuous.measurable.comp
    ((Input3FarCutoff.continuous_radius x).measurable.div_const _))).smul (Input3ExteriorPhysical.measurable i x)
  have hf : Measurable f := ((measurable_weight μ y).mul ((hfar p).sub (hfar p')).norm).indicator (collar_measurable p)
  have hnn (q : Point) : 0≤F q := mul_nonneg (Real.rpow_nonneg (div_nonneg (le_max_right ..) hy.le) _) (norm_nonneg _)
  obtain ⟨hG,hv⟩ := Input3WeightedHeights.integral (C:=A) hm hm' hy
  have ans := Input3SourceMajorant.bound f hf (fun q => indicator_nonneg (fun z _ => hnn z) q)
    _ hG (Input3WeightedHeights.nonnegative hA.le hy) (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs
      by_cases hc : 2*s≤y ∨ 2*y≤s
      · have hgap := Input3ExteriorMove.scale hy hs.1 hc
        have hn : p 3≠s := sub_ne_zero.mp (abs_pos.mp hgap.2)
        have hn' : p' 3≠s := by
          intro e
          have hstep := (radius_coords p p').2
          rw [e] at hstep
          change |y-s|≤d at hstep
          change d≤y/2048 at hsmall
          linarith [hgap.1,le_max_left y s]
        have he (r : Space) : f (pt r s)=(s/y)^μ*‖far ζ i p (pt r s)-far ζ i p' (pt r s)‖ := by
          have hmem : pt r s∈collars p := by simpa only [collars,mem_setOf_eq,pt_height,y] using hc
          dsimp only [f];rw [indicator_of_mem hmem]
          change (max s 0/y)^μ*_ = _
          rw [max_eq_left hs.1.le]
        simp only [he]
        refine ⟨(Input3ExteriorMove.slice_int hζ i hs.1 hs.2 hp hp' hn hn').const_mul _,?_⟩
        rw [integral_const_mul,←Input3WeightedHeights.exact_weight hy hs.1]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H i p p' hp hp' hd hsmall hs.1 hs.2 hc)
          (Real.rpow_nonneg (div_nonneg hs.1.le hy.le) μ)) (inv_nonneg.mpr hs.1.le)
      · have he (r : Space) : f (pt r s)=0 := indicator_of_not_mem (show pt r s∉collars p from fun h =>
          hc (by simpa only [collars,mem_setOf_eq,pt_height,y] using h)) _
        simp only [he,integrableOn_zero,integral_zero,mul_zero,true_and]
        exact Input3WeightedHeights.nonnegative hA.le hy s)
  refine ⟨(integrable_indicator_iff (collar_measurable p)).mp ans.1,?_⟩
  rw [←integral_indicator (collar_measurable p)]
  apply ans.2.trans_eq
  rw [hv];dsimp only [A,y,d];ring

end Input3WeightedCollarMovement

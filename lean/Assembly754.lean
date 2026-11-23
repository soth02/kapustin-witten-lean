import Spatial754
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter intervalIntegral
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWSequential713
open scoped ENNReal Topology
namespace KerRealStep5A5Completion754

theorem spatial_hardy {n : ℕ} (k : Fin 2) (E : SpatialPoint → EuclideanSpace ℝ (Fin n))
    (hS : MemLp (heightDivide k.val E) 2 spatialMeasure) :
    MemLp (heightDivide (k.val + 1) (primitive E)) 2 spatialMeasure ∧
    l2sq (heightDivide (k.val + 1) (primitive E)) ≤
      hardyConstant k ^ 2 * l2sq (heightDivide k.val E) := by
  let S := heightDivide k.val E
  let O := heightDivide (k.val + 1) (primitive E)
  have hrecover : (fun z => z 2 ^ k.val • S z) =ᵐ[spatialMeasure] E := by
    filter_upwards [ae_restrict_mem (by exact measurableSet_lt measurable_const (measurable_pi_apply 2))]
      with z hz
    have hy : 0 < z 2 := hz
    simp [S, heightDivide, smul_smul, ne_of_gt hy]
  have hE : AEStronglyMeasurable E spatialMeasure :=
    (((measurable_pi_apply 2).pow_const k.val).aestronglyMeasurable.smul hS.1).congr hrecover
  have hOm : AEStronglyMeasurable O spatialMeasure :=
    (((measurable_pi_apply 2).pow_const (k.val + 1)).inv.aestronglyMeasurable.smul
      (primitive_aestronglyMeasurable E hE))
  have hsp := hS.comp_measurePreserving spatial_measurePreserving
  have his : Integrable (fun p : Horizontal × ℝ => ‖S (spatialEquiv.symm p)‖ ^ 2)
      (volume.prod rayMeasure) := hsp.norm.integrable_sq
  have hsf : ∀ᵐ x : Horizontal, MemLp (fun y => S (spatialEquiv.symm (x, y))) 2 rayMeasure := by
    filter_upwards [hsp.1.prodMk_left, (integrable_prod_iff his.1).mp his |>.1] with x hm hi
    exact (memLp_two_iff_integrable_sq_norm hm).2 hi
  have hfib : ∀ᵐ x : Horizontal,
      Integrable (fun y => ‖O (spatialEquiv.symm (x, y))‖ ^ 2) rayMeasure ∧
      (∫ y, ‖O (spatialEquiv.symm (x, y))‖ ^ 2 ∂rayMeasure) ≤
        hardyConstant k ^ 2 * ∫ y, ‖S (spatialEquiv.symm (x, y))‖ ^ 2 ∂rayMeasure := by
    filter_upwards [hsf] with x hx
    have hh : MemLp (fun y => O (spatialEquiv.symm (x, y))) 2 rayMeasure ∧
        (∫ y, ‖O (spatialEquiv.symm (x, y))‖ ^ 2 ∂rayMeasure) ≤
          hardyConstant k ^ 2 * ∫ y, ‖S (spatialEquiv.symm (x, y))‖ ^ 2 ∂rayMeasure := by
      fin_cases k
      · have hx' : MemLp (fun y => E (insertHeight (y, x))) 2 rayMeasure := by
          simpa [S, heightDivide, spatialEquiv_symm, insertHeight] using hx
        simpa [O, S, heightDivide, primitive, liftHeight, spatialEquiv_symm, insertHeight,
          hardyConstant, show (2 : ℝ)^2 = 4 by norm_num] using
          (hardy_arbitrary (fun y => E (insertHeight (y, x)))).1 hx'
      · have hx' : MemLp (fun y => y⁻¹ • E (insertHeight (y, x))) 2 rayMeasure := by
          simpa [S, heightDivide, spatialEquiv_symm, insertHeight] using hx
        simpa [O, S, heightDivide, primitive, liftHeight, spatialEquiv_symm, insertHeight,
          hardyConstant, show (2 / 3 : ℝ)^2 = 4 / 9 by norm_num] using
          (hardy_arbitrary (fun y => E (insertHeight (y, x)))).2 hx'
    exact ⟨hh.1.norm.integrable_sq, hh.2⟩
  have hOp := hOm.comp_measurePreserving spatial_measurePreserving
  have hOn : AEStronglyMeasurable (fun p : Horizontal × ℝ => ‖O (spatialEquiv.symm p)‖ ^ 2)
      (volume.prod rayMeasure) := hOp.norm.pow 2
  have hinner : Integrable (fun x : Horizontal => ∫ y, ‖O (spatialEquiv.symm (x, y))‖ ^ 2 ∂rayMeasure) := by
    apply (his.integral_prod_left.const_mul (hardyConstant k ^ 2)).mono' hOn.integral_prod_right'
    filter_upwards [hfib] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    exact hx.2
  have hoi : Integrable (fun p : Horizontal × ℝ => ‖O (spatialEquiv.symm p)‖ ^ 2)
      (volume.prod rayMeasure) := by
    apply (integrable_prod_iff hOn).2
    refine ⟨hfib.mono (fun _ hx => hx.1), ?_⟩
    simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using hinner
  have ho : Integrable (fun z => ‖O z‖ ^ 2) spatialMeasure :=
    (spatial_measurePreserving.integrable_comp_emb spatialEquiv.symm.measurableEmbedding).1 hoi
  refine ⟨(memLp_two_iff_integrable_sq_norm hOm).2 ho, ?_⟩
  change (∫ z, ‖O z‖ ^ 2 ∂spatialMeasure) ≤ hardyConstant k ^ 2 * ∫ z, ‖S z‖ ^ 2 ∂spatialMeasure
  rw [← spatial_measurePreserving.integral_comp spatialEquiv.symm.measurableEmbedding (fun z => ‖O z‖ ^ 2),
    ← spatial_measurePreserving.integral_comp spatialEquiv.symm.measurableEmbedding (fun z => ‖S z‖ ^ 2),
    MeasureTheory.integral_prod _ hoi, MeasureTheory.integral_prod _ his,
    ← MeasureTheory.integral_const_mul]
  exact integral_mono_ae hinner (his.integral_prod_left.const_mul _) (hfib.mono (fun _ hx => hx.2))

end KerRealStep5A5Completion754

import RadialAlgebra719

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialClose719
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Set Filter
open scoped ContDiff Topology

noncomputable def frameMap (e : ℝ) (q : Space) : V →L[ℝ] V :=
  q 2 • ContinuousLinearMap.id ℝ V + (e*q 0) • gamma1 + (e*q 1) • gamma2

theorem frameMap_apply (e : ℝ) (q : Space) (v : V) : frameMap e q v = frame e q v := rfl

theorem frame_smul_base (e c : ℝ) (q : Space) (v : V) :
    frame e (c • q) v = c • frame e q v := by
  simp only [frame, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

theorem U2_scale_pos (f : Field) (q : Space) {s : ℝ} (hs : 0 < s) :
    U2 f (s • q) = ‖q‖⁻¹ • frame 1 q (f (s • q)) := by
  have hc : (s * ‖q‖)⁻¹ * s = ‖q‖⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  simp only [U2, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
    frame_smul_base, smul_smul, hc]

theorem dR2_U2_at (f : RadialTest) {q : Space} (hq : q ≠ 0) :
    dR2 (U2 f.val) q = U2 (dR2 f.val) q := by
  have hf := f.property.1.differentiable (by simp)
  have hU := (U2_closed f.property).1.differentiable (by simp)
  have hline : HasDerivAt (fun s : ℝ => s • q) q 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const q
  have hF : HasDerivAt (fun s : ℝ => f.val (s • q)) (fderiv ℝ f.val q q) 1 := by
    simpa only [one_smul] using (hf (1 • q)).hasFDerivAt.comp_hasDerivAt 1 hline
  have hG : HasDerivAt (fun s : ℝ => ‖q‖⁻¹ • frame 1 q (f.val (s • q)))
      (‖q‖⁻¹ • frame 1 q (fderiv ℝ f.val q q)) 1 := by
    exact ((frameMap 1 q).hasFDerivAt.comp_hasDerivAt 1 hF).const_smul _
  have hGU : HasDerivAt (fun s : ℝ => U2 f.val (s • q))
      (‖q‖⁻¹ • frame 1 q (fderiv ℝ f.val q q)) 1 := by
    apply hG.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact U2_scale_pos f.val q hs
  have hGU' : HasDerivAt (fun s : ℝ => U2 f.val (s • q))
      (fderiv ℝ (U2 f.val) q q) 1 := by
    simpa only [one_smul] using (hU (1 • q)).hasFDerivAt.comp_hasDerivAt 1 hline
  have he := hGU'.unique hGU
  simp only [dR2, U2, map_smul, frame_smul_input]
  rw [he]

end KWKerRealRadialClose719

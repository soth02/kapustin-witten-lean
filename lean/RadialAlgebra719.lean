import AngularClosure719

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialClose719
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Set Filter
open scoped ContDiff Topology RealInnerProductSpace

theorem space_norm_sq (q : Space) : ‖q‖ ^ 2 = q 0^2 + q 1^2 + q 2^2 := by
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, add_assoc]

theorem frame_smul_input (e : ℝ) (q : Space) (c : ℝ) (v : V) :
    frame e q (c • v) = c • frame e q v := by
  simp [frame, map_smul, smul_add, smul_smul, mul_comm, mul_left_comm]

theorem test_zero_off_source (f : RadialTest) {q : Space} (hq : q ∉ sourceDomain) :
    f.val q = 0 := by
  by_contra hn
  exact hq (f.property.2.2 (subset_closure hn))

theorem Uinv2_U2_at {q : Space} (hq : q ≠ 0) (f : Field) :
    Uinv2 (U2 f) q = f q := by
  have hn := norm_ne_zero_iff.mpr hq
  have hc : ‖q‖⁻¹ * (‖q‖⁻¹ * ‖q‖^2) = (1 : ℝ) := by field_simp; ring
  simp only [Uinv2, U2, frame_smul_input, frame_inverse_numerator,
    ← space_norm_sq, smul_smul, hc, one_smul]

theorem U2_Uinv2_at {q : Space} (hq : q ≠ 0) (f : Field) :
    U2 (Uinv2 f) q = f q := by
  have hn := norm_ne_zero_iff.mpr hq
  have hc : ‖q‖⁻¹ * (‖q‖⁻¹ * ‖q‖^2) = (1 : ℝ) := by field_simp; ring
  simp only [Uinv2, U2, frame_smul_input, frame_inverse_numerator',
    ← space_norm_sq, smul_smul, hc, one_smul]

theorem Uinv2_U2 (f : RadialTest) : Uinv2 (U2 f.val) = f.val := by
  funext q
  by_cases hq : q = 0
  · subst q
    simp [Uinv2, U2, test_zero_off_source f source_no_origin]
  · exact Uinv2_U2_at hq f.val

theorem U2_Uinv2 (f : RadialTest) : U2 (Uinv2 f.val) = f.val := by
  funext q
  by_cases hq : q = 0
  · subst q
    simp [Uinv2, U2, test_zero_off_source f source_no_origin]
  · exact U2_Uinv2_at hq f.val

theorem tangent_split (f : Field) (q : Space) (i : Fin 3) :
    nablaRadialTangent f q i = nablaCartesian f q i -
      (q i / ‖q‖^2) • fderiv ℝ f q q := by
  simp only [nablaRadialTangent, radialTangent, nablaCartesian, map_sub, map_smul]
  abel

theorem Xi2_radial_split {q : Space} (hq : q ≠ 0) (f : Field) :
    Xi2 f q = U2 (dR2 f) q + invR (angularAtRadius f) q := by
  have hn := norm_ne_zero_iff.mpr hq
  have hc : ‖q‖⁻¹ * ‖q‖ = (1 : ℝ) := inv_mul_cancel₀ hn
  simp only [Xi2, U2, dR2, angularAtRadius, invR, tangent_split,
    frame, map_smul, map_sub, smul_add, smul_sub, smul_smul, hc, one_smul]
  ext ⟨r,j⟩
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  <;> ring

end KWKerRealRadialClose719

import Input1RadialEuler060
import Input1AngularFactor060
import Input1AngularDegreeZero060
import Input1AngularTrace061
import RadialAlgebra719
import RadialDerivative719
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWKerRealRadialClose719
namespace Input1ConeIdentity061

theorem Xi2_homogeneous (lambda : ℝ) (xi : Core) (q : Space) (hq : q ≠ 0)
    (p : Sphere) (hp : p.val = ‖q‖⁻¹ • q) :
    Xi2 (fun x : Space => ‖x‖ ^ (-lambda) • ambientExtension (UinvCore xi) (‖x‖⁻¹ • x)) q =
      (‖q‖⁻¹ * ‖q‖ ^ (-lambda)) • (Omega xi p - lambda • xi.val p) := by
  let G := ambientExtension (UinvCore xi)
  have hG : Differentiable ℝ G := (ambientExtension_smooth _).differentiable (by simp)
  have hr : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hqp : q = ‖q‖ • p.val := by rw [hp, smul_smul, mul_inv_cancel₀ hr, one_smul]
  have hframe (v : V) : frame 1 q v = ‖q‖ • frame 1 p.val v := by
    conv_lhs => rw [hqp]
    exact frame_smul_base 1 ‖q‖ p.val v
  have hv : G (‖q‖⁻¹ • q) = frame (-1) p.val (xi.val p) := by
    rw [← hp]
    exact ambientExtension_restrict (UinvCore xi) p
  have hinv : frame 1 p.val (frame (-1) p.val (xi.val p)) = xi.val p :=
    U_Uinv p (xi.val p)
  rw [Xi2_radial_split hq]
  have hrad : U2 (dR2 (fun x : Space => ‖x‖ ^ (-lambda) • G (‖x‖⁻¹ • x))) q =
      (‖q‖⁻¹ * ‖q‖ ^ (-lambda)) • (-lambda • xi.val p) := by
    unfold U2
    rw [Input1RadialEuler060.dR2_homogeneous lambda G hG q hq,
      frame_smul_input, frame_smul_input, hv, hframe, hinv]
    simp only [smul_smul]
    congr 1
    field_simp
    <;> ring
  have hang : invR (angularAtRadius
      (fun x : Space => ‖x‖ ^ (-lambda) • G (‖x‖⁻¹ • x))) q =
      (‖q‖⁻¹ * ‖q‖ ^ (-lambda)) • Omega xi p := by
    unfold invR
    rw [Input1AngularFactor060.angularAtRadius_factor lambda G hG q hq,
      Input1AngularDegreeZero060.angularAtRadius_degree_zero G hG q hq, ← hp]
    rw [Input1AngularTrace061.angularAtRadius_sphere_trace]
    rw [smul_smul]
  change U2 (dR2 (fun x : Space => ‖x‖ ^ (-lambda) • G (‖x‖⁻¹ • x))) q +
    invR (angularAtRadius (fun x : Space => ‖x‖ ^ (-lambda) • G (‖x‖⁻¹ • x))) q = _
  rw [hrad, hang, smul_sub, sub_eq_add_neg, neg_smul, smul_neg]
  exact add_comm _ _

end Input1ConeIdentity061

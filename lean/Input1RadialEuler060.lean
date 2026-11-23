import RadialDefinitions718
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open Filter Set
open scoped Topology
namespace Input1RadialEuler060

theorem dR2_homogeneous (lambda : ℝ) (G : Space → V) (hG : Differentiable ℝ G)
    (q : Space) (hq : q ≠ 0) :
    dR2 (fun x : Space => ‖x‖ ^ (-lambda) • G (‖x‖⁻¹ • x)) q =
      (-lambda * ‖q‖⁻¹) • (‖q‖ ^ (-lambda) • G (‖q‖⁻¹ • q)) := by
  have hr : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hr0 : ‖q‖ ≠ 0 := ne_of_gt hr
  let u : Space := ‖q‖⁻¹ • q
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hr0]
  have hqu : ‖q‖ • u = q := by simp [u, smul_smul, hr0]
  let f : Space → V := fun x => ‖x‖ ^ (-lambda) • G (‖x‖⁻¹ • x)
  have hn : DifferentiableAt ℝ (fun x : Space => ‖x‖) q :=
    differentiableAt_id.norm ℝ hq
  have hf : DifferentiableAt ℝ f q :=
    (hn.rpow_const (Or.inl hr0)).smul
      ((hG _).comp q (hn.inv hr0 |>.smul differentiableAt_id))
  have hline : HasDerivAt (fun s : ℝ => q + s • u) u 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) q).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
  have hdf : HasFDerivAt f (fderiv ℝ f q) (q + (0 : ℝ) • u) := by
    simpa using hf.hasFDerivAt
  have hd := hdf.comp_hasDerivAt 0 hline
  have heq : (fun s : ℝ => f (q + s • u)) =ᶠ[𝓝 0]
      (fun s : ℝ => (‖q‖ + s) ^ (-lambda) • G u) := by
    filter_upwards [Ioi_mem_nhds (show -‖q‖ < (0 : ℝ) by linarith)] with s hs
    change -‖q‖ < s at hs
    have hp : 0 < ‖q‖ + s := by linarith
    have hx : q + s • u = (‖q‖ + s) • u := by rw [add_smul, hqu]
    have hxnorm : ‖q + s • u‖ = ‖q‖ + s := by
      rw [hx, norm_smul, hu, Real.norm_eq_abs, abs_of_pos hp, mul_one]
    dsimp [f]
    rw [hxnorm, hx, smul_smul, inv_mul_cancel₀ (ne_of_gt hp), one_smul]
  have hp : HasDerivAt (fun s : ℝ => (‖q‖ + s) ^ (-lambda))
      ((-lambda) * ‖q‖ ^ (-lambda - 1)) 0 := by
    have hshift : HasDerivAt (fun s : ℝ => ‖q‖ + s) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) ‖q‖).add (hasDerivAt_id (0 : ℝ))
    have hpow : HasDerivAt (fun t : ℝ => t ^ (-lambda))
        ((-lambda) * ‖q‖ ^ (-lambda - 1)) (‖q‖ + (0 : ℝ)) := by
      simpa using Real.hasDerivAt_rpow_const (p := -lambda) (Or.inl hr0)
    simpa using hpow.comp 0 hshift
  have hd' := (hp.smul_const (G u)).congr_of_eventuallyEq heq
  have hv := hd.unique hd'
  change fderiv ℝ f q u = _
  rw [hv, Real.rpow_sub_one hr0, div_eq_mul_inv, smul_smul]
  congr 1
  ring

end Input1RadialEuler060

import Input1SameClass
import Input1ConeIdentity061
import Mathlib.MeasureTheory.Constructions.HaarToSphere
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWISpecSourceCompletion735
open KWKerRealDomain722 KWKerRealISpecHilbert722 KWKerRealISpecOmegaExtend726 Filter Set MeasureTheory
open scoped Topology ContDiff
namespace Input1ConeWeakLift

abbrev Ray := Ioi (0 : ℝ)

noncomputable def direction (x : Space) (hx : x ≠ 0) : Sphere :=
  ⟨‖x‖⁻¹ • x, by simp [Metric.mem_sphere, dist_zero_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), norm_ne_zero_iff.mpr hx]⟩

noncomputable def lift (lambda : ℝ) (f : Sphere → V) (x : Space) : V :=
  if hx : x = 0 then 0 else ‖x‖ ^ (-lambda) • Uinv (direction x hx) (f (direction x hx))

noncomputable def coreLift (lambda : ℝ) (xi : Core) (x : Space) : V :=
  ‖x‖ ^ (-lambda) • ambientExtension (UinvCore xi) (‖x‖⁻¹ • x)

theorem lift_ray (lambda : ℝ) (f : Sphere → V) (p : Sphere) (r : ℝ) (hr : 0 < r) :
    lift lambda f (r • p.val) = r ^ (-lambda) • Uinv p (f p) := by
  have hu : ‖p.val‖ = 1 := by simp
  have hn : ‖r • p.val‖ = r := by simp [norm_smul,Real.norm_eq_abs,hr.le,hu]
  have hx : r • p.val ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hr)
  have hd : direction (r • p.val) hx = p := by
    apply Subtype.ext
    change ‖r • p.val‖⁻¹ • r • p.val = p.val
    rw [hn,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  simp [lift,hx,hn,hd]

theorem coreLift_eq (lambda : ℝ) (xi : Core) (x : Space) (hx : x ≠ 0) :
    coreLift lambda xi x = lift lambda xi.val x := by
  simp only [coreLift,lift,dif_neg hx]
  congr 1
  exact ambientExtension_restrict (UinvCore xi) (direction x hx)

theorem residual_ray (lambda : ℝ) (xi : Core) (p : Sphere) (r : ℝ) (hr : 0 < r) :
    Xi2 (coreLift lambda xi) (r • p.val) =
      (r⁻¹ * r ^ (-lambda)) • (Omega xi p - lambda • xi.val p) := by
  have hu : ‖p.val‖ = 1 := by simp
  have hn : ‖r • p.val‖ = r := by simp [norm_smul,Real.norm_eq_abs,hr.le,hu]
  have hx : r • p.val ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hr)
  apply (Input1ConeIdentity061.Xi2_homogeneous lambda xi _ hx p ?_).trans
  · rw [hn]
  · rw [hn,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

theorem graph_approximation (lambda : ℝ) (z : SourceHS735)
    (he : sourceOmega735 z = lambda • sourceInclusion735 z) :
    ∃ xi : ℕ → Core,
      Tendsto (fun n => coreL2 (xi n)) atTop (𝓝 (sourceInclusion735 z)) ∧
      Tendsto (fun n => omegaL2 (xi n) - lambda • coreL2 (xi n)) atTop (𝓝 0) := by
  let h := Input1AngularBounds034.angular_bounds
  obtain ⟨u,hu,huz⟩ := mem_closure_iff_seq_limit.mp (sourceEmbed_dense z)
  choose xi hxi' using hu
  have hxi : Tendsto (fun n => sourceEmbed (xi n)) atTop (𝓝 z) := by simpa only [hxi'] using huz
  have hi := ((iS.comp (sourceEquiv h).toContinuousLinearMap).continuous.tendsto z).comp hxi
  have ho := (((omegaExtension h).continuous.comp (sourceEquiv h).continuous).tendsto z).comp hxi
  have hi' : Tendsto (fun n => coreL2 (xi n)) atTop (𝓝 (sourceInclusion735 z)) := by
    rw [sourceInclusion_commutes h]
    simpa [Function.comp_def,sourceEquiv_core,iS_coreEmbed] using hi
  have ho' : Tendsto (fun n => omegaL2 (xi n)) atTop (𝓝 (sourceOmega735 z)) := by
    rw [sourceOmega_commutes h,Omega2_eq_extension h]
    simpa [Function.comp_def,sourceEquiv_core,omegaExtension_core] using ho
  refine ⟨xi,hi',?_⟩
  simpa [he] using ho'.sub (hi'.const_smul lambda)

theorem coreLift_smoothAt (lambda : ℝ) (xi : Core) {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (coreLift lambda xi) x := by
  have hn : ContDiffAt ℝ ∞ (fun q : Space => ‖q‖) x := contDiffAt_id.norm ℝ hx
  exact (hn.rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).smul
    ((ambientExtension_smooth _).contDiffAt.comp x ((hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id))

theorem measurable_lift (lambda : ℝ) (f : Sphere → V) (hf : Measurable f) :
    Measurable (lift lambda f) := by
  apply measurable_of_measurable_on_compl_singleton (0 : Space)
  let n : {x : Space | x ≠ 0} → Sphere := fun q => direction q.val q.property
  have hn : Measurable n :=
    ((measurable_subtype_coe.norm.inv).smul measurable_subtype_coe).subtype_mk
  have hc (j : Fin 3) : Measurable (fun q => (n q).val j) :=
    ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.measurable.comp
      measurable_subtype_coe).comp hn
  have hv := hf.comp hn
  have hU : Measurable (fun q => Uinv (n q) (f (n q))) :=
    ((hc 2).smul hv).add (((measurable_const.mul (hc 0)).smul (gamma1.continuous.measurable.comp hv))) |>.add
      ((measurable_const.mul (hc 1)).smul (gamma2.continuous.measurable.comp hv))
  have hh := (measurable_subtype_coe.norm.pow_const (-lambda)).smul hU
  convert hh using 1
  funext q
  exact dif_neg (q.property : q.val ≠ 0)

theorem measurable_coreLift (lambda : ℝ) (xi : Core) : Measurable (coreLift lambda xi) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro q hq
  exact (coreLift_smoothAt lambda xi hq).continuousAt.continuousWithinAt

end Input1ConeWeakLift
#print axioms Input1ConeWeakLift.graph_approximation
#print axioms Input1ConeWeakLift.residual_ray

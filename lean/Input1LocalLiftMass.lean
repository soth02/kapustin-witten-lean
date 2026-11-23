import Input1PolarShell
import Input1ConeWeakLift
import Input1SquaredMass
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open Input1ConeWeakLift
open scoped ENNReal Topology ContDiff
namespace Input1LocalLiftMass

theorem norm_Uinv (p : Sphere) (v : V) : ‖Uinv p v‖ = ‖v‖ := by
  rw [← U_preserves_norm p (Uinv p v), U_Uinv]

theorem bound (lambda : ℝ) (K : Set Space) (hK : IsCompact K) (hu : K ⊆ {x : Space | 0 < x 2}) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : Sphere → V), Measurable f →
      (∫⁻ x in K, ‖lift lambda f x‖ₑ ^ 2) ≤ C * ∫⁻ p, ‖f p‖ₑ ^ 2 ∂area := by
  have hw : ContinuousOn (fun r : ℝ => r ^ (-lambda)) (Ioi 0) := by
    intro r hr
    have h : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ (-lambda)) r :=
      contDiffAt_id.rpow_const_of_ne (ne_of_gt hr)
    exact h.continuousAt.continuousWithinAt
  obtain ⟨C,hC,hm⟩ := Input1PolarShell.mass_bound K hK hu _ hw
  refine ⟨C,hC,fun f hf => hm (lift lambda f) f
    (((measurable_lift lambda f hf).enorm.pow_const 2).indicator hK.measurableSet) ?_⟩
  intro r hr p _
  rw [lift_ray lambda f p r hr,norm_smul, Real.norm_eq_abs,norm_Uinv]

theorem local_memLp (lambda : ℝ) (f : Sphere → V) (hm : Measurable f) (hf : MemLp f 2 area)
    (K : Set Space) (hK : IsCompact K) (hu : K ⊆ {x : Space | 0 < x 2}) :
    MemLp (lift lambda f) 2 (volume.restrict K) := by
  obtain ⟨C,hC,hb⟩ := bound lambda K hK hu
  exact (Input1SquaredMass.memLp_iff _).mpr ⟨(measurable_lift lambda f hm).aestronglyMeasurable,
    (hb f hm).trans_lt (ENNReal.mul_lt_top hC.lt_top ((Input1SquaredMass.memLp_iff f).mp hf).2)⟩

theorem error_on (lambda : ℝ) (xi : Core) (f : Sphere → V) (x : Space) (hx : x ≠ 0) :
    coreLift lambda xi x - lift lambda f x = lift lambda (fun p => xi.val p - f p) x := by
  rw [coreLift_eq lambda xi x hx]
  simp only [lift,dif_neg hx,← smul_sub]
  congr 1
  simp only [Uinv,frame,map_sub,smul_sub]
  abel

theorem residual_norm_ray (lambda : ℝ) (xi : Core) (r : ℝ) (hr : 0 < r) (p : Sphere) :
    ‖Xi2 (coreLift lambda xi) (r • p.val)‖ =
      ‖lift (lambda+1) (fun s => Omega xi s - lambda • xi.val s) (r • p.val)‖ := by
  rw [residual_ray lambda xi p r hr,lift_ray _ _ p r hr,norm_smul,norm_smul,norm_Uinv]
  rw [show -(lambda+1) = (-1) + (-lambda) by ring,Real.rpow_add hr,Real.rpow_neg_one]

theorem residual_norm_on (lambda : ℝ) (xi : Core) (x : Space) (hx : x ≠ 0) :
    ‖Xi2 (coreLift lambda xi) x‖ =
      ‖lift (lambda+1) (fun s => Omega xi s - lambda • xi.val s) x‖ := by
  let p := direction x hx
  have hr : ‖x‖ • p.val = x := by
    change ‖x‖ • ‖x‖⁻¹ • x = x
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
  simpa only [hr] using residual_norm_ray lambda xi ‖x‖ (norm_pos_iff.mpr hx) p

end Input1LocalLiftMass
#print axioms Input1LocalLiftMass.bound
#print axioms Input1LocalLiftMass.local_memLp
#print axioms Input1LocalLiftMass.residual_norm_on

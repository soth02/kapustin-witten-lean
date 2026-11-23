import NewtonFarIntegral
import ScalarHessianConsumerLocalization
import NewtonCancellationCutoff

/-! Literal centered source pairings and a near-region bound. All volume
integrals use the original coordinates, and no kernel equation is supplied. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonHolderPair
open KWA3ScalarRescaleDefs KWScalarHessianConsumer MeasureTheory Set Metric Filter
open KWNewtonKernel (newton newton_smooth actual_hessian_bound)
open KWNewtonCancellation (truncatedRadial)
open scoped ContDiff Topology

def sourcePair (epsilon : ℝ) (chi g : Spatial→ℝ) (x : Spatial)
    (i j : Fin 3) (z : Spatial) : ℝ :=
  chi (z-x)*hessian (newton epsilon) (z-x) i j*(g z-g x)

theorem source_pair_continuous (epsilon : ℝ) (he : epsilon≠0) (chi g : Spatial→ℝ)
    (hc : Continuous chi) (hg : Continuous g) (x : Spatial) (i j : Fin 3) :
    Continuous (sourcePair epsilon chi g x i j) := by
  have hk := (derivative_smooth _ (derivative_smooth _ (newton_smooth epsilon he) i) j).continuous
  exact ((hc.comp (continuous_id.sub continuous_const)).mul
    (hk.comp (continuous_id.sub continuous_const))).mul (hg.sub continuous_const)

theorem source_pair_integrable (epsilon : ℝ) (he : epsilon≠0) (chi g : Spatial→ℝ)
    (hc : Continuous chi) (hcc : HasCompactSupport chi) (hg : Continuous g)
    (x : Spatial) (i j : Fin 3) : Integrable (sourcePair epsilon chi g x i j) := by
  have hk := (derivative_smooth _ (derivative_smooth _ (newton_smooth epsilon he) i) j).continuous
  have hi : Integrable (fun u=>chi u*(hessian (newton epsilon) u i j*(g (x+u)-g x))) :=
    (hc.mul (hk.mul ((hg.comp (continuous_const.add continuous_id)).sub continuous_const))).integrable_of_hasCompactSupport
      (scalar_localized_compact chi _ hcc)
  change Integrable (fun z=>chi (z-x)*hessian (newton epsilon) (z-x) i j*(g z-g x))
  simpa only [add_sub_cancel,mul_assoc] using hi.comp_sub_right x

theorem source_pair_recenter (epsilon : ℝ) (chi g : Spatial→ℝ)
    (x : Spatial) (i j : Fin 3) :
    (∫z,sourcePair epsilon chi g x i j z)=
      ∫u,chi u*hessian (newton epsilon) u i j*(g (x+u)-g x) := by
  have h := integral_add_left_eq_self x (μ:=volume) (f:=sourcePair epsilon chi g x i j)
  simpa only [sourcePair,add_sub_cancel_left] using h.symm

theorem source_near_majorant (epsilon : ℝ) (chi g b : Spatial→ℝ)
    (D F B R : ℝ) (hD : 0≤D) (hF : 0≤F) (hB : 0≤B)
    (hc : ∀u,|chi u|≤D) (hb : ∀z,|b z|≤B)
    (hg : ∀z w,|g z-g w|≤F*(dist z w)^(1/3:ℝ))
    (x : Spatial) (hs : ∀z,b z≠0→‖z-x‖<R) (i j : Fin 3) (z : Spatial) :
    |b z*sourcePair epsilon chi g x i j z|≤
      (4*B*D*F)*truncatedRadial R (z-x) := by
  by_cases hbz : b z=0
  · rw [hbz,zero_mul,abs_zero]
    exact mul_nonneg (by positivity) (KWNewtonCancellation.truncated_radial_nonneg R _)
  by_cases hz : z=x
  · subst z
    simp only [sourcePair,sub_self,mul_zero,abs_zero]
    exact mul_nonneg (by positivity) (KWNewtonCancellation.truncated_radial_nonneg R _)
  have hzx : z-x≠0 := sub_ne_zero.mpr hz
  have hmem : z-x∈KWNewtonCancellation.scalarBox R := by
    simpa only [KWNewtonCancellation.scalarBox,mem_ball,dist_zero_right] using hs z hbz
  rw [truncatedRadial,indicator_of_mem hmem]
  have hk := actual_hessian_bound epsilon (z-x) hzx i j
  have hv : |g z-g x|≤F*‖z-x‖^(1/3:ℝ) := by simpa only [dist_eq_norm] using hg z x
  calc
    _ = |b z| * |chi (z-x)| * |hessian (newton epsilon) (z-x) i j| * |g z-g x| := by
      simp only [sourcePair,abs_mul];ring
    _ ≤ B*D*(4*‖z-x‖^(-3:ℝ))*(F*‖z-x‖^(1/3:ℝ)) := by
      gcongr
      · exact hb z
      · exact hc (z-x)
    _ = (4*B*D*F)*(‖z-x‖^(-3:ℝ)*‖z-x‖^(1/3:ℝ)) := by ring
    _ = _ := by rw [KWNewtonCancellation.cancelled_power _ hzx]

theorem source_near_integral (epsilon : ℝ) (he : epsilon≠0) (chi g b : Spatial→ℝ)
    (hc : Continuous chi) (hg : Continuous g) (hb : Continuous b)
    (D F B R : ℝ) (hD : 0≤D) (hF : 0≤F) (hB : 0≤B) (hR : 0≤R)
    (hcb : ∀u,|chi u|≤D) (hbb : ∀z,|b z|≤B)
    (hgh : ∀z w,|g z-g w|≤F*(dist z w)^(1/3:ℝ))
    (x : Spatial) (hs : ∀z,b z≠0→‖z-x‖<R) (i j : Fin 3) :
    Integrable (fun z=>b z*sourcePair epsilon chi g x i j z) ∧
    |∫z,b z*sourcePair epsilon chi g x i j z|≤23328*B*D*F*R^(1/3:ℝ) := by
  have hm := (KWNewtonCancellation.truncated_radial_integrable R).comp_sub_right x
  have hi := hm.const_mul (4*B*D*F)
  have hbnd (z : Spatial) : ‖b z*sourcePair epsilon chi g x i j z‖≤
      (4*B*D*F)*truncatedRadial R (z-x) :=
    source_near_majorant epsilon chi g b D F B R hD hF hB hcb hbb hgh x hs i j z
  refine ⟨hi.mono' (hb.mul (source_pair_continuous epsilon he chi g hc hg x i j)).aestronglyMeasurable
    (Eventually.of_forall hbnd),?_⟩
  have hnorm := norm_integral_le_of_norm_le hi (Eventually.of_forall hbnd)
  rw [integral_const_mul,integral_sub_right_eq_self] at hnorm
  exact hnorm.trans ((mul_le_mul_of_nonneg_left (KWNewtonCancellation.truncated_radial_integral R hR)
    (by positivity : 0≤4*B*D*F)).trans_eq (by ring))

end KWNewtonHolderPair

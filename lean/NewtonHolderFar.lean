import NewtonCutoffDifference
import NewtonNearCutoffGeometry
import NewtonHolderPair

/-! The actual far source term preserves exponent1/3. The near cutoff is
literal, and both majorant integrals are already proved in dimension three. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonHolderFar
open KWA3ScalarRescaleDefs KWNewtonCutoffDifference KWNewtonFarIntegral
open KWNewtonNearCutoff KWNewtonHolderPair KWScalarHessianConsumer
open KWNewtonCancellation (truncatedRadial)
open KWNewtonKernel (newton newton_smooth)
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

def farSource (epsilon : ℝ) (chi g : Spatial→ℝ) (x y : Spatial)
    (i j : Fin 3) (z : Spatial) : ℝ :=
  (1-nearCutoff chi x y z)*
    ((cutoffKernel epsilon chi i j (z-x)-cutoffKernel epsilon chi i j (z-y))*(g z-g x))

def farConstant (D L : ℝ) : ℝ :=
  (1+D)*(2304*D*farMass+8*L*5832*(19/16:ℝ)^(1/3:ℝ))

theorem far_constant_nonneg (D L : ℝ) (hD : 0≤D) (hL : 0≤L) : 0≤farConstant D L := by
  have hm := far_mass_nonneg
  unfold farConstant
  positivity

theorem far_source_majorant (epsilon : ℝ) (he : epsilon≠0) (chi g : Spatial→ℝ)
    (D L F : ℝ) (hD : 0≤D) (hL : 0≤L) (hF : 0≤F)
    (hcb : ∀z,|chi z|≤D) (hLip : ∀a b,|chi a-chi b|≤L*‖a-b‖)
    (hcs : tsupport chi⊆ball (0:Spatial) (3/16))
    (hco : ∀z∈ball (0:Spatial) (1/16),chi z=1)
    (hgh : ∀a b,|g a-g b|≤F*(dist a b)^(1/3:ℝ))
    (x y : Spatial) (hxy : 0<dist x y) (hone : dist x y≤1) (i j : Fin 3) (z : Spatial) :
    |farSource epsilon chi g x y i j z|≤
      ((1+D)*(2304*D*F*dist x y))*farPower (dist x y) (z-y)+
      ((1+D)*(8*L*F*dist x y))*truncatedRadial (19/16) (z-y) := by
  by_cases hw : 1-nearCutoff chi x y z=0
  · rw [farSource,hw,zero_mul,abs_zero]
    exact add_nonneg (mul_nonneg (by positivity) (far_nonneg _ _))
      (mul_nonneg (by positivity) (KWNewtonCancellation.truncated_radial_nonneg _ _))
  have hb : 4*dist x y≤‖z-y‖ := by
    by_contra hn
    have ht := near_cutoff_plateau chi hco x y hxy z (lt_of_not_ge hn)
    exact hw (by rw [ht];ring)
  have hnorm : ‖(z-x)-(z-y)‖=dist x y := by
    have heq : (z-x)-(z-y)=y-x := by abel
    rw [heq,norm_sub_rev,dist_eq_norm]
  have hz : z-y≠0 := norm_pos_iff.mp (by linarith)
  have hh : ‖(z-x)-(z-y)‖≤‖z-y‖/2 := by rw [hnorm];linarith
  have hg : |g z-g x|≤F*‖z-x‖^(1/3:ℝ) := by simpa only [dist_eq_norm] using hgh z x
  have hp := supported_weighted_far_bound epsilon he chi D L F (3/16) hD hL hF hcb hLip hcs
    (z-x) (z-y) hz hh (by simpa only [hnorm] using hone) (g z-g x) hg i j
  rw [hnorm,show (3/16:ℝ)+1=19/16 by norm_num] at hp
  have hbnd : |1-nearCutoff chi x y z|≤1+D :=
    (abs_sub _ _).trans (by simpa using add_le_add_left (near_cutoff_bound chi D hcb x y z) 1)
  rw [farSource,abs_mul]
  exact (mul_le_mul hbnd hp (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem far_source_continuous (epsilon : ℝ) (he : epsilon≠0) (chi g : Spatial→ℝ)
    (hc : Continuous chi) (hg : Continuous g) (x y : Spatial) (i j : Fin 3) :
    Continuous (farSource epsilon chi g x y i j) := by
  have hk : Continuous (cutoffKernel epsilon chi i j) :=
    hc.mul (derivative_smooth _ (derivative_smooth _ (newton_smooth epsilon he) i) j).continuous
  exact (continuous_const.sub (near_cutoff_continuous chi hc x y)).mul
    (((hk.comp (continuous_id.sub continuous_const)).sub
      (hk.comp (continuous_id.sub continuous_const))).mul (hg.sub continuous_const))

theorem far_source_integral (epsilon : ℝ) (he : epsilon≠0) (chi g : Spatial→ℝ)
    (hc : Continuous chi) (hg : Continuous g)
    (D L F : ℝ) (hD : 0≤D) (hL : 0≤L) (hF : 0≤F)
    (hcb : ∀z,|chi z|≤D) (hLip : ∀a b,|chi a-chi b|≤L*‖a-b‖)
    (hcs : tsupport chi⊆ball (0:Spatial) (3/16))
    (hco : ∀z∈ball (0:Spatial) (1/16),chi z=1)
    (hgh : ∀a b,|g a-g b|≤F*(dist a b)^(1/3:ℝ))
    (x y : Spatial) (hxy : 0<dist x y) (hone : dist x y≤1) (i j : Fin 3) :
    Integrable (farSource epsilon chi g x y i j) ∧
    |∫z,farSource epsilon chi g x y i j z|≤farConstant D L*F*(dist x y)^(1/3:ℝ) := by
  have hi1 := ((far_integrable (dist x y) hxy).comp_sub_right y).const_mul
    ((1+D)*(2304*D*F*dist x y))
  have hi2 := ((KWNewtonCancellation.truncated_radial_integrable (19/16)).comp_sub_right y).const_mul
    ((1+D)*(8*L*F*dist x y))
  have hbnd := far_source_majorant epsilon he chi g D L F hD hL hF hcb hLip hcs hco hgh x y hxy hone i j
  refine ⟨(hi1.add hi2).mono' (far_source_continuous epsilon he chi g hc hg x y i j).aestronglyMeasurable
    (Eventually.of_forall hbnd),?_⟩
  have hnorm := norm_integral_le_of_norm_le (f := farSource epsilon chi g x y i j)
    (hi1.add hi2) (Eventually.of_forall hbnd)
  simp only [Pi.add_apply] at hnorm
  rw [integral_add hi1 hi2,integral_const_mul,integral_const_mul,
    integral_sub_right_eq_self,integral_sub_right_eq_self] at hnorm
  have ht := KWNewtonCancellation.truncated_radial_integral (19/16) (by norm_num)
  have hp := Real.self_le_rpow_of_le_one hxy.le hone (by norm_num : (1/3:ℝ)≤1)
  have htail := displacement_far_integral (dist x y) hxy
  have hn : (1+D)*(2304*D*F*dist x y)*(∫z,farPower (dist x y) z)=
      ((1+D)*(2304*D*farMass)*F)*(dist x y)^(1/3:ℝ) := by
    calc
      _ = ((1+D)*2304*D*F)*(dist x y*(∫z,farPower (dist x y) z)) := by ring
      _ = _ := by rw [htail];ring
  rw [hn] at hnorm
  have hsecond : (1+D)*(8*L*F*dist x y)*(∫z,truncatedRadial (19/16) z)≤
      (1+D)*(8*L*5832*(19/16:ℝ)^(1/3:ℝ))*F*(dist x y)^(1/3:ℝ) := by
    calc
      _ ≤ (1+D)*(8*L*F*dist x y)*(5832*(19/16:ℝ)^(1/3:ℝ)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ (1+D)*(8*L*F*(dist x y)^(1/3:ℝ))*(5832*(19/16:ℝ)^(1/3:ℝ)) := by gcongr
      _ = _ := by ring
  unfold farConstant
  exact hnorm.trans ((add_le_add_left hsecond _).trans_eq (by ring))

end KWNewtonHolderFar

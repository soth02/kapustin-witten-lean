import NewtonFarDifference
import NewtonFarIntegral
import NewtonCancellationMeasure

/-! Actual cutoff-kernel differences on a far segment. The cutoff data are
ordinary value and Lipschitz bounds; the kernel bounds are proved derivatives. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonCutoffDifference
open KWA3ScalarRescaleDefs KWNewtonFarDifference KWNewtonFarIntegral
open KWNewtonCancellation Set Metric
open KWNewtonKernel (newton actual_hessian_bound)

def cutoffKernel (epsilon : ℝ) (chi : Spatial→ℝ) (i j : Fin 3) (z : Spatial) : ℝ :=
  chi z*hessian (newton epsilon) z i j

theorem cutoff_kernel_far_difference (epsilon : ℝ) (he : epsilon≠0)
    (chi : Spatial→ℝ) (D L : ℝ) (hD : 0≤D) (hL : 0≤L)
    (hc : ∀z,|chi z|≤D) (hlip : ∀a b,|chi a-chi b|≤L*‖a-b‖)
    (a b : Spatial) (hb : b≠0) (hab : ‖a-b‖≤‖b‖/2) (i j : Fin 3) :
    |cutoffKernel epsilon chi i j a-cutoffKernel epsilon chi i j b|≤
      1152*D*‖a-b‖*‖b‖^(-4:ℝ)+4*L*‖a-b‖*‖b‖^(-3:ℝ) := by
  have hsplit : cutoffKernel epsilon chi i j a-cutoffKernel epsilon chi i j b=
      chi a*(hessian (newton epsilon) a i j-hessian (newton epsilon) b i j)+
      (chi a-chi b)*hessian (newton epsilon) b i j := by
    unfold cutoffKernel
    ring
  rw [hsplit]
  have hfirst := mul_le_mul (hc a) (hessian_far_difference epsilon he a b hb hab i j)
    (abs_nonneg _) hD
  have hsecond := mul_le_mul (hlip a b) (actual_hessian_bound epsilon b hb i j)
    (abs_nonneg _) (mul_nonneg hL (norm_nonneg _))
  calc
    _ ≤ |chi a| * |hessian (newton epsilon) a i j-hessian (newton epsilon) b i j|+
        |chi a-chi b| * |hessian (newton epsilon) b i j| := by
      simpa only [abs_mul] using abs_add
        (chi a*(hessian (newton epsilon) a i j-hessian (newton epsilon) b i j))
        ((chi a-chi b)*hessian (newton epsilon) b i j)
    _ ≤ D*(1152*‖a-b‖*‖b‖^(-4:ℝ))+(L*‖a-b‖)*(4*‖b‖^(-3:ℝ)) := add_le_add hfirst hsecond
    _ = _ := by ring

theorem source_increment_far_bound (a b : Spatial) (hab : ‖a-b‖≤‖b‖/2)
    (F q : ℝ) (hF : 0≤F) (hq : |q|≤F*‖a‖^(1/3:ℝ)) :
    |q|≤2*F*‖b‖^(1/3:ℝ) := by
  have ha : ‖a‖≤2*‖b‖ := by
    have ht := norm_add_le (a-b) b
    rw [sub_add_cancel] at ht
    linarith [norm_nonneg b]
  have hp := Real.rpow_le_rpow (norm_nonneg a) ha (by norm_num : (0:ℝ)≤1/3)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (norm_nonneg b)] at hp
  have ht : (2:ℝ)^(1/3:ℝ)≤2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (1/3:ℝ)≤1)
  have hpow : ‖a‖^(1/3:ℝ)≤2*‖b‖^(1/3:ℝ) :=
    hp.trans (mul_le_mul_of_nonneg_right ht (by positivity))
  exact hq.trans (by nlinarith [mul_le_mul_of_nonneg_left hpow hF])

theorem weighted_cutoff_kernel_far_difference (epsilon : ℝ) (he : epsilon≠0)
    (chi : Spatial→ℝ) (D L F : ℝ) (hD : 0≤D) (hL : 0≤L) (hF : 0≤F)
    (hc : ∀z,|chi z|≤D) (hlip : ∀a b,|chi a-chi b|≤L*‖a-b‖)
    (a b : Spatial) (hb : b≠0) (hab : ‖a-b‖≤‖b‖/2)
    (q : ℝ) (hq : |q|≤F*‖a‖^(1/3:ℝ)) (i j : Fin 3) :
    |(cutoffKernel epsilon chi i j a-cutoffKernel epsilon chi i j b)*q|≤
      2304*D*F*‖a-b‖*‖b‖^(-11/3:ℝ)+8*L*F*‖a-b‖*‖b‖^(-8/3:ℝ) := by
  rw [abs_mul]
  have hk := cutoff_kernel_far_difference epsilon he chi D L hD hL hc hlip a b hb hab i j
  have hsource := source_increment_far_bound a b hab F q hF hq
  have hmult := mul_le_mul hk hsource (abs_nonneg _) (by positivity)
  have hp : ‖b‖^(-4:ℝ)*‖b‖^(1/3:ℝ)=‖b‖^(-11/3:ℝ) := by
    rw [←Real.rpow_add (norm_pos_iff.mpr hb)]
    norm_num
  have heq : (1152*D*‖a-b‖*‖b‖^(-4:ℝ)+4*L*‖a-b‖*‖b‖^(-3:ℝ))*
      (2*F*‖b‖^(1/3:ℝ))=
      2304*D*F*‖a-b‖*‖b‖^(-11/3:ℝ)+8*L*F*‖a-b‖*‖b‖^(-8/3:ℝ) := by
    calc
      _ = 2304*D*F*‖a-b‖*(‖b‖^(-4:ℝ)*‖b‖^(1/3:ℝ))+
          8*L*F*‖a-b‖*(‖b‖^(-3:ℝ)*‖b‖^(1/3:ℝ)) := by ring
      _ = _ := by rw [hp,cancelled_power b hb]
  exact heq ▸ hmult

theorem supported_weighted_far_bound (epsilon : ℝ) (he : epsilon≠0)
    (chi : Spatial→ℝ) (D L F R : ℝ) (hD : 0≤D) (hL : 0≤L) (hF : 0≤F)
    (hc : ∀z,|chi z|≤D) (hlip : ∀a b,|chi a-chi b|≤L*‖a-b‖)
    (hs : tsupport chi⊆ball (0:Spatial) R)
    (a b : Spatial) (hb : b≠0) (hab : ‖a-b‖≤‖b‖/2) (hone : ‖a-b‖≤1)
    (q : ℝ) (hq : |q|≤F*‖a‖^(1/3:ℝ)) (i j : Fin 3) :
    |(cutoffKernel epsilon chi i j a-cutoffKernel epsilon chi i j b)*q|≤
      2304*D*F*‖a-b‖*farPower ‖a-b‖ b+
        8*L*F*‖a-b‖*truncatedRadial (R+1) b := by
  have hfar : b∈(ball (0:Spatial) ‖a-b‖)ᶜ := by
    simp only [mem_compl_iff,mem_ball,dist_zero_right,not_lt]
    linarith [norm_nonneg b]
  rw [farPower,indicator_of_mem hfar]
  by_cases hbin : b∈ball (0:Spatial) (R+1)
  · rw [truncatedRadial,indicator_of_mem (show b∈scalarBox (R+1) from hbin)]
    exact weighted_cutoff_kernel_far_difference epsilon he chi D L F hD hL hF hc hlip a b hb hab q hq i j
  · have hbn : R+1≤‖b‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using hbin
    have han : R≤‖a‖ := by
      have htri := norm_add_le (b-a) a
      rw [sub_add_cancel,norm_sub_rev] at htri
      linarith
    have hbzero : chi b=0 := by
      by_contra h
      have hh := hs (subset_tsupport _ h)
      simp only [mem_ball,dist_zero_right] at hh
      linarith
    have hazero : chi a=0 := by
      by_contra h
      have hh := hs (subset_tsupport _ h)
      simp only [mem_ball,dist_zero_right] at hh
      linarith
    simp only [cutoffKernel,hazero,hbzero,zero_mul,sub_zero,abs_zero]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (truncated_radial_nonneg _ _))

end KWNewtonCutoffDifference

import NewtonMassScale
import NewtonCancellationMeasure
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The actual three-dimensional far majorant has mass O(h^(-2/3)).
Multiplication by a displacement h therefore preserves Holder exponent1/3. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonFarIntegral
open KWA3ScalarRescaleDefs MeasureTheory Set Metric

def farPower (h : ℝ) : Spatial→ℝ :=
  (ball (0:Spatial) h)ᶜ.indicator (fun x=>‖x‖^(-11/3:ℝ))

theorem far_nonneg (h : ℝ) (x : Spatial) : 0≤farPower h x :=
  indicator_nonneg (fun x _=>Real.rpow_nonneg (norm_nonneg x) _) x

theorem far_measurable (h : ℝ) : Measurable (farPower h) :=
  (measurable_norm.pow_const _).indicator measurableSet_ball.compl

theorem far_unit_bound (x : Spatial) :
    farPower 1 x≤(2:ℝ)^(11/3:ℝ)*(1+‖x‖)^(-11/3:ℝ) := by
  by_cases hx : x∈(ball (0:Spatial) 1)ᶜ
  · have hn : 1≤‖x‖ := by simpa only [mem_compl_iff,mem_ball,dist_zero_right,not_lt] using hx
    rw [farPower,indicator_of_mem hx]
    have hm : 1+‖x‖≤2*‖x‖ := by linarith
    have hp := Real.rpow_le_rpow_of_exponent_nonpos (by positivity : 0<1+‖x‖) hm
      (by norm_num : (-11/3:ℝ)≤0)
    have hprod : (2:ℝ)^(11/3:ℝ)*(2*‖x‖)^(-11/3:ℝ)=‖x‖^(-11/3:ℝ) := by
      rw [Real.mul_rpow (by norm_num) (norm_nonneg x),←mul_assoc,←Real.rpow_add (by norm_num : (0:ℝ)<2)]
      norm_num
    rw [←hprod]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  · rw [farPower,indicator_of_not_mem hx]
    positivity

theorem far_unit_integrable : Integrable (farPower 1) := by
  have hi : Integrable (fun x : Spatial=>(1+‖x‖)^(-11/3:ℝ)) := by
    simpa only [neg_div] using (integrable_one_add_norm (E:=Spatial) (μ:=volume)
      (r:=(11/3:ℝ)) (by norm_num : (Module.finrank ℝ Spatial:ℝ)<(11/3:ℝ)))
  apply (hi.const_mul ((2:ℝ)^(11/3:ℝ))).mono' (far_measurable 1).aestronglyMeasurable
  filter_upwards [] with x
  simpa only [Real.norm_of_nonneg (far_nonneg 1 x)] using far_unit_bound x

def farMass : ℝ := ∫x : Spatial,farPower 1 x

theorem far_mass_nonneg : 0≤farMass := integral_nonneg (far_nonneg 1)

theorem far_scaling (h : ℝ) (hh : 0<h) (x : Spatial) :
    farPower h (h • x)=h^(-11/3:ℝ)*farPower 1 x := by
  have hm : h • x∈(ball (0:Spatial) h)ᶜ ↔ x∈(ball (0:Spatial) 1)ᶜ := by
    simp only [mem_compl_iff,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
    constructor <;> intro ht hn <;> apply ht
    · nlinarith
    · exact (mul_lt_mul_left hh).mp (by simpa using hn)
  by_cases hx : x∈(ball (0:Spatial) 1)ᶜ
  · rw [farPower,indicator_of_mem (hm.mpr hx),farPower,indicator_of_mem hx]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh,Real.mul_rpow hh.le (norm_nonneg x)]
  · rw [farPower,indicator_of_not_mem (by simpa only [hm] using hx),farPower,indicator_of_not_mem hx,mul_zero]

theorem far_integrable (h : ℝ) (hh : 0<h) : Integrable (farPower h) := by
  apply (integrable_comp_smul_iff volume (farPower h) hh.ne').mp
  simpa only [far_scaling h hh] using far_unit_integrable.const_mul (h^(-11/3:ℝ))

theorem far_integral (h : ℝ) (hh : 0<h) :
    (∫x : Spatial,farPower h x)=h^(-2/3:ℝ)*farMass := by
  have hs := Measure.integral_comp_smul_of_nonneg volume (farPower h) h (hR:=hh.le)
  have hn : Module.finrank ℝ Spatial=3 := by simp
  simp only [far_scaling h hh,integral_const_mul,hn,smul_eq_mul] at hs
  have hm := congrArg (fun q : ℝ=>h^3*q) hs
  have hp : h^3*h^(-11/3:ℝ)=h^(-2/3:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hh]
    norm_num
  have hc : h^3*((h^3)⁻¹*(∫x : Spatial,farPower h x))=∫x : Spatial,farPower h x := by
    field_simp
  simpa only [←mul_assoc,hp,hc,farMass] using hm.symm

theorem displacement_far_integral (h : ℝ) (hh : 0<h) :
    h*(∫x : Spatial,farPower h x)=farMass*h^(1/3:ℝ) := by
  rw [far_integral h hh]
  have hp : h*h^(-2/3:ℝ)=h^(1/3:ℝ) := by
    have he := Real.rpow_add hh (1:ℝ) (-2/3:ℝ)
    norm_num at he
    simpa only [neg_div] using he.symm
  calc
    _ = (h*h^(-2/3:ℝ))*farMass := by ring
    _ = _ := by rw [hp]; ring

end KWNewtonFarIntegral

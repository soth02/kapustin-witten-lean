import NewtonKernelDefs
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Positive finite normalization of the literal three-dimensional Newtonian
Laplacian. No value of pi or spherical-coordinate formula is supplied. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonKernel
open MeasureTheory

def massDensity (x : Spatial) : ℝ := 3*(denominator 1 x)^(-5/2:ℝ)
def newtonMass : ℝ := ∫x : Spatial,massDensity x
def regularizedMass (epsilon : ℝ) (x : Spatial) : ℝ :=
  3*epsilon^2*(denominator epsilon x)^(-5/2:ℝ)

theorem mass_density_positive (x : Spatial) : 0<massDensity x := by
  exact mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (denominator_pos_regularized 1 (by norm_num) x) _)

theorem mass_density_continuous : Continuous massDensity := by
  apply continuous_const.mul
  exact (denominator_continuous 1).rpow_const (fun x=>Or.inl
    (denominator_pos_regularized 1 (by norm_num) x).ne')

theorem mass_density_bound (x : Spatial) :
    massDensity x≤3*(1+‖x‖^2)^(-5/2:ℝ) := by
  have hb : 0<1+‖x‖^2 := by positivity
  have hd : 1+‖x‖^2≤denominator 1 x := by
    simpa [denominator] using add_le_add_left (coordinate_norm_sq_le_sum x) 1
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb hd (by norm_num))
    (by norm_num)

theorem mass_density_integrable : Integrable massDensity := by
  have hi : Integrable (fun x : Spatial=>(1+‖x‖^2)^(-5/2:ℝ)) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E:=Spatial) (μ:=volume) (r:=5) (by norm_num)
    exact h
  apply (hi.const_mul 3).mono' mass_density_continuous.aestronglyMeasurable
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs,abs_of_pos (mass_density_positive x)] using mass_density_bound x

theorem newton_mass_positive : 0<newtonMass := by
  apply integral_pos_of_integrable_nonneg_nonzero mass_density_continuous
    mass_density_integrable (fun x=>(mass_density_positive x).le) (x:=(0:Spatial))
  exact (mass_density_positive 0).ne'

theorem denominator_scaling (epsilon : ℝ) (x : Spatial) :
    denominator epsilon (epsilon • x)=epsilon^2*denominator 1 x := by
  unfold denominator spatialSquare
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,one_pow,Finset.mul_sum,mul_add,mul_one]

theorem regularized_mass_scaling (epsilon : ℝ) (he : 0<epsilon) (x : Spatial) :
    regularizedMass epsilon (epsilon • x)=massDensity x/epsilon^3 := by
  have hp : (epsilon^2)^(-5/2:ℝ)=epsilon^(-5:ℝ) := by
    rw [←Real.rpow_natCast epsilon 2,←Real.rpow_mul he.le]
    norm_num
  have he5 : epsilon^(-5:ℝ)=(epsilon^5)⁻¹ := by
    rw [Real.rpow_neg he.le]
    exact congrArg Inv.inv (Real.rpow_natCast epsilon 5)
  unfold regularizedMass massDensity
  rw [denominator_scaling,Real.mul_rpow (sq_nonneg _) (denominator_nonneg 1 x),hp,he5]
  field_simp
  ring

end KWNewtonKernel

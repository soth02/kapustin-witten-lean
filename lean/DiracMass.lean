import DiracKernelSmooth
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
namespace KWDiracKernel
open KWTargetPerturbation MeasureTheory
open scoped ContDiff

def massDensity (x : Point) : ℝ := 4/(denominator 1 x)^3
def kernelMass : ℝ := ∫x:Point,massDensity x

theorem coordinate_norm_sq_le_sum (x : Point) :
    ‖x‖^2 ≤ ∑i:Fin 4,(x i)^2 := by
  have hs : 0 ≤ ∑i:Fin 4,(x i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hn : ‖x‖ ≤ Real.sqrt (∑i:Fin 4,(x i)^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) hs).mpr
    rw [sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  nlinarith [Real.sq_sqrt hs,Real.sqrt_nonneg (∑i:Fin 4,(x i)^2),norm_nonneg x]

theorem mass_density_positive (x : Point) : 0 < massDensity x := by
  unfold massDensity
  exact div_pos (by norm_num) (pow_pos (denominator_pos 1 (by norm_num) x) 3)

theorem mass_density_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) massDensity := by
  exact contDiff_const.div ((denominator_smooth 1).pow 3)
    (fun x => pow_ne_zero 3 (denominator_pos 1 (by norm_num) x).ne')

theorem mass_density_bound (x : Point) :
    massDensity x ≤ 4*((1+‖x‖^2)^(-3 : ℝ)) := by
  have hden : 1+‖x‖^2 ≤ denominator 1 x := by
    simpa only [denominator,one_pow] using add_le_add_left (coordinate_norm_sq_le_sum x) 1
  have hb : 0 < 1+‖x‖^2 := by positivity
  have hr : (1+‖x‖^2)^(-3 : ℝ) = ((1+‖x‖^2)^(3:ℕ))⁻¹ := by
    rw [Real.rpow_neg hb.le]
    exact congrArg Inv.inv (Real.rpow_natCast (1+‖x‖^2) 3)
  rw [hr]
  change 4/(denominator 1 x)^3 ≤ _
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply inv_anti₀ (pow_pos hb 3)
  exact pow_le_pow_left₀ hb.le hden 3

/-- The normalization mass is finite, without a spherical-coordinate or pi
evaluation: a four-dimensional Japanese-bracket majorant is enough. -/
theorem mass_density_integrable : Integrable massDensity := by
  have hi : Integrable (fun x : Point => ((1:ℝ)+‖x‖^2)^(-3:ℝ)) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := Point) (μ := volume)
      (r := 6) (by norm_num)
    convert h using 1
    norm_num
  apply (hi.const_mul 4).mono' mass_density_smooth.continuous.aestronglyMeasurable
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs,abs_of_pos (mass_density_positive x)] using mass_density_bound x

theorem kernel_mass_positive : 0 < kernelMass := by
  apply integral_pos_of_integrable_nonneg_nonzero mass_density_smooth.continuous
    mass_density_integrable (fun x => (mass_density_positive x).le) (x := (0:Point))
  exact (mass_density_positive 0).ne'

end KWDiracKernel

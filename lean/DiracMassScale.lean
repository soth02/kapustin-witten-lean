import DiracMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
namespace KWDiracKernel
open KWTargetPerturbation MeasureTheory

def regularizedMass (epsilon : ℝ) (x : Point) : ℝ :=
  4*epsilon^2/(denominator epsilon x)^3

def normalizedMass (epsilon : ℝ) (x : Point) : ℝ :=
  regularizedMass epsilon x/kernelMass

theorem denominator_scaling (epsilon : ℝ) (x : Point) :
    denominator epsilon (epsilon • x) = epsilon^2*denominator 1 x := by
  unfold denominator
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,one_pow,Finset.mul_sum,mul_add,mul_one]

/-- The literal regularized divergence has the dimension-four scaling.
The numerator epsilon squared is necessary for this identity. -/
theorem regularized_mass_scaling (epsilon : ℝ) (he : epsilon ≠ 0) (x : Point) :
    regularizedMass epsilon (epsilon • x) = massDensity x/epsilon^4 := by
  unfold regularizedMass massDensity
  rw [denominator_scaling]
  field_simp [he,(denominator_pos 1 (by norm_num) x).ne']
  ring

theorem regularized_mass_integral (epsilon : ℝ) (he : 0 < epsilon) :
    (∫x:Point,regularizedMass epsilon x) = kernelMass := by
  have h := Measure.integral_comp_smul_of_nonneg volume (regularizedMass epsilon) epsilon
    (hR := he.le)
  simp only [regularized_mass_scaling epsilon he.ne',integral_div] at h
  have hn : Module.finrank ℝ Point = 4 := by simp
  rw [hn,smul_eq_mul] at h
  change kernelMass/epsilon^4 = (epsilon^4)⁻¹*(∫x:Point,regularizedMass epsilon x) at h
  field_simp at h
  exact h.symm

theorem regularized_mass_integrable (epsilon : ℝ) (he : 0 < epsilon) :
    Integrable (regularizedMass epsilon) :=
  Integrable.of_integral_ne_zero (by rw [regularized_mass_integral epsilon he]; exact kernel_mass_positive.ne')

theorem normalized_mass_integral (epsilon : ℝ) (he : 0 < epsilon) :
    (∫x:Point,normalizedMass epsilon x) = 1 := by
  unfold normalizedMass
  rw [integral_div,regularized_mass_integral epsilon he]
  exact div_self kernel_mass_positive.ne'

theorem normalized_mass_integrable (epsilon : ℝ) (he : 0 < epsilon) :
    Integrable (normalizedMass epsilon) :=
  (regularized_mass_integrable epsilon he).div_const kernelMass

/-- A real change of variables with the actual four-dimensional volume.
The test function is arbitrary; no integrability assumption hides the scaling. -/
theorem regularized_test_change_variables (epsilon : ℝ) (he : 0 < epsilon)
    (x : Point) (g : Point → ℝ) :
    (∫y:Point,regularizedMass epsilon (x-y)*g y) =
      ∫z:Point,massDensity z*g (x-epsilon • z) := by
  let f : Point → ℝ := fun y => regularizedMass epsilon y*g (x-y)
  have hr : (∫y:Point,regularizedMass epsilon (x-y)*g y) = ∫y:Point,f y := by
    rw [← integral_add_left_eq_self x (μ := volume) (f := f),← integral_neg_eq_self]
    congr 1
    funext y
    dsimp [f]
    simp [sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
  rw [hr]
  have hs := Measure.integral_comp_smul_of_nonneg volume f epsilon (hR := he.le)
  have hn : Module.finrank ℝ Point = 4 := by simp
  rw [hn,smul_eq_mul] at hs
  have heq : (fun z : Point => f (epsilon • z)) =
      fun z => (massDensity z*g (x-epsilon • z))/epsilon^4 := by
    funext z
    dsimp [f]
    rw [regularized_mass_scaling epsilon he.ne',div_mul_eq_mul_div]
  rw [heq,integral_div] at hs
  field_simp at hs
  exact hs.symm

end KWDiracKernel

import NewtonMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The literal regularized Laplacian mass has dimension-three scaling.
Its exact positive normalization is kept as an integral. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonKernel
open MeasureTheory

theorem regularized_mass_positive (epsilon : ℝ) (he : 0<epsilon) (x : Spatial) :
    0<regularizedMass epsilon x := by
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos he))
    (Real.rpow_pos_of_pos (denominator_pos_regularized epsilon he.ne' x) _)

theorem regularized_mass_even (epsilon : ℝ) (x : Spatial) :
    regularizedMass epsilon (-x)=regularizedMass epsilon x := by
  simp [regularizedMass,denominator,spatialSquare]

theorem regularized_mass_integral (epsilon : ℝ) (he : 0<epsilon) :
    (∫x : Spatial,regularizedMass epsilon x)=newtonMass := by
  have h := Measure.integral_comp_smul_of_nonneg volume (regularizedMass epsilon) epsilon
    (hR:=he.le)
  simp only [regularized_mass_scaling epsilon he,integral_div] at h
  have hn : Module.finrank ℝ Spatial=3 := by simp
  rw [hn,smul_eq_mul] at h
  change newtonMass/epsilon^3=(epsilon^3)⁻¹*(∫x : Spatial,regularizedMass epsilon x) at h
  field_simp at h
  exact h.symm

theorem regularized_mass_integrable (epsilon : ℝ) (he : 0<epsilon) :
    Integrable (regularizedMass epsilon) :=
  Integrable.of_integral_ne_zero (by rw [regularized_mass_integral epsilon he]; exact newton_mass_positive.ne')

theorem regularized_test_change_variables (epsilon : ℝ) (he : 0<epsilon)
    (x : Spatial) (g : Spatial→ℝ) :
    (∫y : Spatial,regularizedMass epsilon (x-y)*g y)=
      ∫z : Spatial,massDensity z*g (x-epsilon • z) := by
  let f : Spatial→ℝ := fun y=>regularizedMass epsilon y*g (x-y)
  have hr : (∫y : Spatial,regularizedMass epsilon (x-y)*g y)=∫y : Spatial,f y := by
    rw [←integral_add_left_eq_self x (μ:=volume) (f:=f),←integral_neg_eq_self]
    congr 1
    funext y
    dsimp [f]
    simp [sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
  rw [hr]
  have hs := Measure.integral_comp_smul_of_nonneg volume f epsilon (hR:=he.le)
  have hn : Module.finrank ℝ Spatial=3 := by simp
  rw [hn,smul_eq_mul] at hs
  have heq : (fun z : Spatial=>f (epsilon • z))=
      fun z=>(massDensity z*g (x-epsilon • z))/epsilon^3 := by
    funext z
    dsimp [f]
    rw [regularized_mass_scaling epsilon he,div_mul_eq_mul_div]
  rw [heq,integral_div] at hs
  field_simp at hs
  exact hs.symm

end KWNewtonKernel

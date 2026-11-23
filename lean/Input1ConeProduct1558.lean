import Input1UpperGraphGeometry1547
import Input2HchartHbox489
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Input1ConeProduct1558
abbrev E := Input1UpperGraphGeometry1547.E

theorem density_factor (z : E) (r : ℝ) :
    ENNReal.ofReal (r ^ 2 / Input1UpperGraphGeometry1547.height z) =
      ENNReal.ofReal (r ^ 2) *
        ENNReal.ofReal ((Input1UpperGraphGeometry1547.height z)⁻¹) := by
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg r)]

theorem product_radial_integral (A : Set E) (hA : MeasurableSet A)
    (hAB : A ⊆ Input1UpperGraphGeometry1547.B) :
    (∫⁻ p in A.prod (Set.Ioo (0 : ℝ) 1),
      ENNReal.ofReal (p.2 ^ 2 / Input1UpperGraphGeometry1547.height p.1)
      ∂((volume : Measure E).prod (volume : Measure ℝ))) =
    ENNReal.ofReal (1 / 3 : ℝ) *
      (∫⁻ z in A, ENNReal.ofReal ((Input1UpperGraphGeometry1547.height z)⁻¹)
        ∂(volume : Measure E)) := by
  have hm : Measurable (fun p : E × ℝ =>
      ENNReal.ofReal (p.2 ^ 2 / Input1UpperGraphGeometry1547.height p.1)) :=
    ((measurable_snd.pow_const 2).div
      (Input1UpperGraphGeometry1547.continuous_height.measurable.comp measurable_fst)).ennreal_ofReal
  calc
    _ = ∫⁻ z in A, ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r ^ 2 / Input1UpperGraphGeometry1547.height z) :=
      setLIntegral_prod _ hm.aemeasurable
    _ = _ := by
      simp_rw [density_factor]
      have inner (z : E) :
          (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) *
            ENNReal.ofReal ((Input1UpperGraphGeometry1547.height z)⁻¹)) =
          (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2)) *
            ENNReal.ofReal ((Input1UpperGraphGeometry1547.height z)⁻¹) :=
        lintegral_mul_const _ (measurable_id.pow_const 2).ennreal_ofReal
      simp_rw [inner]
      rw [Input2HchartHbox489.hrad_eq]
      exact lintegral_const_mul _
        (Input1UpperGraphGeometry1547.continuous_height.measurable.inv.ennreal_ofReal)
end Input1ConeProduct1558

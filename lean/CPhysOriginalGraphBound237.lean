import CPhysOriginalGraphWindow237
import CPhysDomainAnDensityIntegrable138
import CPhysDomainBnDensityIntegrable125
import CPhysOutputCurrentIdentification144
import CPhysRiccatiMassBound162
set_option autoImplicit false
open MeasureTheory KWCPhys363 Filter
open scoped BigOperators ENNReal Matrix
namespace CPhysOriginalGraphBound237

/-- Exhaustion of the accepted window, with the original matrix current and measure. -/
theorem original_real_graph_bound
    (n : ℤ) (hn : n ≠ 0) (g : P) (hg : Dn n g) :
    (∫ h in Set.Ioo (0 : ℝ) 1, AnDensity n g h) ≤
      (5 : ℝ) * (∫ h in Set.Ioo (0 : ℝ) 1,
        square (Tn n g h - (1 / 2 : ℂ) • extend g h)) +
      (69 : ℝ) * (∫ h in Set.Ioo (0 : ℝ) 1, square (extend g h)) := by
  let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun h =>
    CPhysOutputHermitianSymmetries134.lift (CPhysOutputHermitianSymmetries134.R h) +
    (Complex.I * (n : ℂ)) •
      CPhysOutputHermitianSymmetries134.lift (CPhysOutputHermitianSymmetries134.B h)
  let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun h =>
    (s h : ℂ) • (CPhysOutputHermitianSymmetries134.lift X * Z h)
  let J : ℝ → ℝ := fun h =>
    (∑ i : Fin 24, ∑ j : Fin 24,
      star (extend g h i) * K h i j * extend g h j).re
  have hAi := CPhysDomainAnDensityIntegrable138.domain_anDensity_integrable n g hg
  have hBi := CPhysDomainBnDensityIntegrable125.domain_bnDensity_integrable n g hg
  have hMi := CPhysRiccatiMassBound162.domain_mass_integrable n g hg
  have hA01 := CPhysRiccatiMassBound162.subinterval_integrable _ hAi 0 1
    le_rfl le_rfl zero_le_one
  have hB01 := CPhysRiccatiMassBound162.subinterval_integrable _ hBi 0 1
    le_rfl le_rfl zero_le_one
  have hM01 := CPhysRiccatiMassBound162.subinterval_integrable _ hMi 0 1
    le_rfl le_rfl zero_le_one
  have hAlim := CPhysRiccatiMassBound162.primitive_limit _ 0 zero_lt_one hA01
  have hBlim := CPhysRiccatiMassBound162.primitive_limit _ 0 zero_lt_one hB01
  have hMlim := CPhysRiccatiMassBound162.primitive_limit _ 0 zero_lt_one hM01
  have hJlim : Tendsto J (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) :=
    CPhysOutputCurrentIdentification144.matrix_current_pole_limit n g hg
  have hRlim := ((hBlim.const_mul (5 : ℝ)).add
    (hMlim.const_mul (69 : ℝ))).sub (hJlim.const_mul (5 : ℝ))
  simp only [mul_zero, sub_zero] at hRlim
  have hbound : (∫ h in (0 : ℝ)..1, AnDensity n g h) ≤
      5 * (∫ h in (0 : ℝ)..1,
        square (Tn n g h - (1 / 2 : ℂ) • extend g h)) +
      69 * (∫ h in (0 : ℝ)..1, square (extend g h)) := by
    apply le_of_tendsto_of_tendsto hAlim hRlim
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with c hc
    exact CPhysOriginalGraphWindow237.literal_original_graph_window n hn g hg c hc.1 hc.2
  simpa only [intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] using hbound

theorem literal_original_graph_bound
    (n : ℤ) (hn : n ≠ 0) (g : P) (hg : Dn n g) :
    An n g ≤ ENNReal.ofReal (5 : ℝ) * Bn n g +
      ENNReal.ofReal (69 : ℝ) *
        (∫⁻ h : ℝ in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (square (extend g h))) := by
  have hMi := CPhysRiccatiMassBound162.domain_mass_integrable n g hg
  have hMnn : 0 ≤ (∫ h in Set.Ioo (0 : ℝ) 1, square (extend g h)) :=
    integral_nonneg (fun _ => CPhysRiccatiMassBound162.square_nonneg _)
  have hBnn : 0 ≤ (∫ h in Set.Ioo (0 : ℝ) 1,
      square (Tn n g h - (1 / 2 : ℂ) • extend g h)) :=
    integral_nonneg (fun _ => CPhysRiccatiMassBound162.square_nonneg _)
  have hMass : (∫⁻ h : ℝ in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (square (extend g h))) =
      ENNReal.ofReal (∫ h in Set.Ioo (0 : ℝ) 1, square (extend g h)) := by
    exact (ofReal_integral_eq_lintegral_ofReal hMi
      (Eventually.of_forall (fun _ => CPhysRiccatiMassBound162.square_nonneg _))).symm
  rw [CPhysDomainAnDensityIntegrable138.domain_An_eq_ofReal_integral n g hg,
    CPhysDomainBnDensityIntegrable125.domain_Bn_eq_ofReal_integral n g hg, hMass]
  have hreal := ENNReal.ofReal_le_ofReal (original_real_graph_bound n hn g hg)
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) hBnn)
      (mul_nonneg (by norm_num) hMnn),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 69)] at hreal
  exact hreal
end CPhysOriginalGraphBound237

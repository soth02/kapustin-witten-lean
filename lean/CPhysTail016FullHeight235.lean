import CPhysTail016ConditionalWindow231
import CPhysDomainAnDensityIntegrable138
import CPhysDomainBnDensityIntegrable125
import CPhysOutputCurrentIdentification144
import CPhysRiccatiMassBound162
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped BigOperators ENNReal Matrix
namespace CPhysTail016FullHeight235

/-- The retained height-derivative energy is genuinely integrable on `(0,1)`:
it is continuous there and dominated by the accepted integrable `AnDensity`. -/
theorem heightDeriv_energy_integrable (n : ℤ) (g : P) (hg : Dn n g) :
    IntegrableOn (fun h : ℝ => p h * square (heightDeriv g h)) (Set.Ioo (0 : ℝ) 1) := by
  have hA := CPhysDomainAnDensityIntegrable138.domain_anDensity_integrable n g hg
  have hDc := CPhysWindowSmooth145.profile_deriv_continuous n g hg
  have hsqD : ContinuousOn (fun u => square (heightDeriv g u)) (Set.Ioo 0 1) := by
    unfold square
    exact continuousOn_finset_sum _ fun k _ => (hDc k).norm.pow 2
  have hpc : ContinuousOn p (Set.Ioo 0 1) := by
    unfold p
    fun_prop
  have hcont : ContinuousOn (fun h : ℝ => p h * square (heightDeriv g h)) (Set.Ioo 0 1) :=
    hpc.mul hsqD
  refine Integrable.mono' hA (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall ?_)
  intro h hh
  have hp : 0 < p h := by
    unfold p
    nlinarith [hh.1, hh.2]
  have hE : 0 ≤ square (extend g h) :=
    CPhysDomainAnDensityIntegrable138.square_nonneg _
  have hD : 0 ≤ square (heightDeriv g h) :=
    CPhysDomainAnDensityIntegrable138.square_nonneg _
  have hAng : 0 ≤ square (angular n g h) :=
    CPhysDomainAnDensityIntegrable138.square_nonneg _
  have hpD : 0 ≤ p h * square (heightDeriv g h) := mul_nonneg hp.le hD
  rw [Real.norm_eq_abs, abs_of_nonneg hpD]
  show p h * square (heightDeriv g h) ≤
    square (extend g h) / 4 + p h * square (heightDeriv g h) +
      square (angular n g h) / p h + square (extend g h) / h ^ 2
  have h1 : 0 ≤ square (extend g h) / 4 := div_nonneg hE (by norm_num)
  have h2 : 0 ≤ square (angular n g h) / p h := div_nonneg hAng hp.le
  have h3 : 0 ≤ square (extend g h) / h ^ 2 := div_nonneg hE (sq_nonneg h)
  linarith

/-- An `IntegrableOn (0,1)` density has interval primitives converging to its full
integral as `c → 1⁻`. -/
theorem primitive_tendsto (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1)) :
    Filter.Tendsto (fun c => ∫ u in (0 : ℝ)..c, f u)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (∫ u in Set.Ioo (0 : ℝ) 1, f u)) := by
  have hii := CPhysRiccatiMassBound162.subinterval_integrable f hf 0 1 le_rfl le_rfl zero_le_one
  have ht := CPhysRiccatiMassBound162.primitive_limit f 0 zero_lt_one hii
  rwa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at ht

theorem literal_tail016_full_height_of_base_four
    (hBase : ∀ (h : ℝ), 0 < h → h < 1 → ∀ (u : C24),
      0 ≤
        square (fun k => Complex.I * (4 : ℂ) * u k +
          mv G u k + (a h : ℂ) * mv L u k) / p h +
        (∑ i : Fin 24, ∑ j : Fin 24, star (u i) *
          (CPhysOutputHermitianSymmetries134.lift
            (ZPN209.litN h (s h)) i j) * u j).re /
              (h ^ 2 * (q h) ^ 2) +
        (1 / (16 * h ^ 2) + 39 / 64) * square u -
        (1 / 16 : ℝ) * square
          (fun k => Complex.I * (4 : ℂ) * u k + mv G u k) / p h)
    (n : ℤ) (hn : 4 ≤ n) (g : P) (hg : Dn n g) :
    (1 / 16 : ℝ) *
        (∫ h in Set.Ioo (0 : ℝ) 1, AnDensity n g h) +
      (7 / 16 : ℝ) *
        (∫ h in Set.Ioo (0 : ℝ) 1,
          p h * square (heightDeriv g h)) ≤
      ∫ h in Set.Ioo (0 : ℝ) 1,
        square (Tn n g h - (1 / 2 : ℂ) • KWCPhys363.extend g h) := by
  -- the actual current of the T16W window, in the T16W (HKS lift) spelling
  let Jw : ℝ → ℝ := fun h =>
    (∑ i : Fin 24, ∑ j : Fin 24,
      star (extend g h i) *
        ((s h : ℂ) • (CPhysOutputHermitianSymmetries134.lift X *
          (CPhysOutputHermitianSymmetries134.lift (CPhysOutputHermitianSymmetries134.R h) +
            (Complex.I * (n : ℂ)) • CPhysOutputHermitianSymmetries134.lift
              (CPhysOutputHermitianSymmetries134.B h)))) i j *
        extend g h j).re
  -- seam: the accepted JHI pole limit is a limit of this same current
  have hJ : Filter.Tendsto Jw (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) :=
    CPhysOutputCurrentIdentification144.matrix_current_pole_limit n g hg
  have hA := CPhysDomainAnDensityIntegrable138.domain_anDensity_integrable n g hg
  have hO := CPhysDomainBnDensityIntegrable125.domain_bnDensity_integrable n g hg
  have hD := heightDeriv_energy_integrable n g hg
  have tA := primitive_tendsto _ hA
  have tD := primitive_tendsto _ hD
  have tO := primitive_tendsto _ hO
  have hL := (tA.const_mul (1 / 16 : ℝ)).add (tD.const_mul (7 / 16 : ℝ))
  have hR := tO.sub hJ
  have hev : ∀ᶠ c in nhdsWithin (1 : ℝ) (Set.Iio 1),
      (1 / 16 : ℝ) * (∫ h in (0 : ℝ)..c, AnDensity n g h) +
        (7 / 16 : ℝ) * (∫ h in (0 : ℝ)..c, p h * square (heightDeriv g h)) ≤
      (∫ h in (0 : ℝ)..c, square (Tn n g h - (1 / 2 : ℂ) • extend g h)) - Jw c := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with c hc
    exact CPhysTail016ConditionalWindow231.literal_tail016_window_of_base_four
      hBase n hn g hg c hc.1 hc.2
  have := le_of_tendsto_of_tendsto hL hR hev
  simpa using this

end CPhysTail016FullHeight235

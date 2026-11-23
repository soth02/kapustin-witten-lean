import CPhysTail016FullHeight235
import CPhysConjugateEnergy013
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped BigOperators ENNReal Matrix
namespace CPhysTail016SignedBound235
/-- Nonnegativity on the actual open height domain. -/
theorem heightDeriv_integral_nonneg (g : P) :
    0 ≤ ∫ h in Set.Ioo (0 : ℝ) 1, p h * square (heightDeriv g h) := by
  apply integral_nonneg_of_ae
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall ?_)
  intro h hh
  have hp : 0 ≤ p h := by
    unfold p
    nlinarith [hh.1, hh.2]
  exact mul_nonneg hp (CPhysDomainAnDensityIntegrable138.square_nonneg _)

/-- The output square has nonnegative full-height integral. -/
theorem output_integral_nonneg (n : ℤ) (g : P) :
    0 ≤ ∫ h in Set.Ioo (0 : ℝ) 1,
      square (Tn n g h - (1 / 2 : ℂ) • extend g h) := by
  exact integral_nonneg fun h => CPhysDomainAnDensityIntegrable138.square_nonneg _

/-- Positive tail channel with the unchanged frozen finite base-four binder. -/
theorem literal_positive_tail016_of_base_four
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
    (n : ℤ) (hn : 4 ≤ n) :
    KWMW43Channels.ChanBound1 KWCPhys363.c_phys (16 : ℝ) n := by
  change ∀ g : P, Dn n g → An n g ≤ ENNReal.ofReal (16 : ℝ) * Bn n g
  intro g hg
  have hFull := CPhysTail016FullHeight235.literal_tail016_full_height_of_base_four
    hBase n hn g hg
  have hD := heightDeriv_integral_nonneg g
  have hB := output_integral_nonneg n g
  have hReal : (∫ h in Set.Ioo (0 : ℝ) 1, AnDensity n g h) ≤
      16 * (∫ h in Set.Ioo (0 : ℝ) 1,
        square (Tn n g h - (1 / 2 : ℂ) • extend g h)) := by
    linarith
  rw [CPhysDomainAnDensityIntegrable138.domain_An_eq_ofReal_integral n g hg,
    CPhysDomainBnDensityIntegrable125.domain_Bn_eq_ofReal_integral n g hg]
  calc
    _ ≤ ENNReal.ofReal (16 * (∫ h in Set.Ioo (0 : ℝ) 1,
        square (Tn n g h - (1 / 2 : ℂ) • extend g h))) :=
      ENNReal.ofReal_le_ofReal hReal
    _ = _ := ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)

theorem literal_signed_tail016_of_base_four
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
    (n : ℤ) (hn : 4 ≤ |n|) :
    KWMW43Channels.ChanBound1 KWCPhys363.c_phys (16 : ℝ) n := by
  by_cases hn0 : 0 ≤ n
  · have hn4 : 4 ≤ n := by simpa only [abs_of_nonneg hn0] using hn
    exact literal_positive_tail016_of_base_four hBase n hn4
  · have hnneg : n < 0 := lt_of_not_ge hn0
    have hm4 : 4 ≤ -n := by simpa only [abs_of_neg hnneg] using hn
    have hm := literal_positive_tail016_of_base_four hBase (-n) hm4
    simpa only [neg_neg] using KWCPhysConjugateEnergy013.bound_conjugate 16 (-n) hm
end CPhysTail016SignedBound235

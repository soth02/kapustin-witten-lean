import CPhysSignedBilinearGreenWindow160
import CPhysDomainBnDensityBound125

set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped BigOperators Matrix
namespace CPhysSignedBilinearPairingIntegrability173

theorem pairing_norm_le (u v : C24) :
    ‖∑ i : Fin 24, star (u i) * v i‖ ≤ square u + square v := by
  calc
    ‖∑ i : Fin 24, star (u i) * v i‖ ≤
        ∑ i : Fin 24, ‖star (u i) * v i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 24, (‖u i‖ ^ 2 + ‖v i‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖u i‖ - ‖v i‖), sq_nonneg ‖u i‖, sq_nonneg ‖v i‖]
    _ = square u + square v := by simp only [square, Finset.sum_add_distrib]

theorem signed_pairing_abs_le (u v t1 t2 : C24) :
    |((∑ i : Fin 24, star (u i) * t2 i) -
      (∑ i : Fin 24, star (t1 i) * v i)).re| ≤
      square u + square t2 + square t1 + square v := by
  calc
    _ ≤ ‖(∑ i : Fin 24, star (u i) * t2 i) -
        (∑ i : Fin 24, star (t1 i) * v i)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖∑ i : Fin 24, star (u i) * t2 i‖ +
        ‖∑ i : Fin 24, star (t1 i) * v i‖ := norm_sub_le _ _
    _ ≤ _ := by linarith [pairing_norm_le u t2, pairing_norm_le t1 v]

theorem domain_unshifted_output_bound (n : ℤ) (g : P) (hg : Dn n g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, h ∈ Set.Ioo (0 : ℝ) 1 →
      square (Tn n g h) ≤ C := by
  obtain ⟨CJ, hCJ, hJ⟩ := CPhysDomainPoleJetBound122.domain_pole_jet_bound n g hg
  obtain ⟨CB, hCB, hB⟩ := CPhysDomainBnDensityBound125.domain_bnDensity_bounded n g hg
  refine ⟨2 * CB + CJ, by positivity, ?_⟩
  intro h hh
  have he := (hJ h hh).1
  have hb := hB h hh
  have hadd := CPhysDomainConnectionPoleWeight132.square_add_le
    (Tn n g h - (1/2 : ℂ) • extend g h) ((1/2 : ℂ) • extend g h)
  have hid : Tn n g h - (1/2 : ℂ) • extend g h +
      (1/2 : ℂ) • extend g h = Tn n g h := sub_add_cancel _ _
  have hhalf : square ((1/2 : ℂ) • extend g h) = (1/4 : ℝ) * square (extend g h) := by
    have hc : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
    rw [hc, CPhysDomainConnectionPoleWeight132.square_real_smul]
    norm_num
  rw [hid, hhalf] at hadd
  nlinarith

theorem signed_pairing_continuousOn
    (n : ℤ) (g1 g2 : P) (hg1 : Dn n g1) (hg2 : Dn n g2) :
    ContinuousOn (fun h => ((∑ i : Fin 24, star (extend g1 h i) * Tn n g2 h i) -
      (∑ i : Fin 24, star (Tn n g1 h i) * extend g2 h i)).re) (Set.Ioo (0 : ℝ) 1) := by
  let J : ℝ → ℝ := fun u => (-s u) *
    (∑ i : Fin 24, star (extend g1 u i) * mv X (extend g2 u) i).re
  have hE1 := contDiffOn_pi.1
    (CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g1 hg1)
  have hE2 := contDiffOn_pi.1
    (CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g2 hg2)
  have hmv : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => mv X (extend g2 u) i) (Set.Ioo 0 1) := by
    intro i
    exact ContDiffOn.sum fun k _ =>
      (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun _ : ℝ => (X i k : ℂ)) (Set.Ioo 0 1)).mul (hE2 k)
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => ∑ i : Fin 24,
      star (extend g1 u i) * mv X (extend g2 u) i) (Set.Ioo 0 1) :=
    ContDiffOn.sum (s := Finset.univ) fun i _ =>
      (Complex.conjCLE.contDiff.comp_contDiffOn (hE1 i)).mul (hmv i)
  have hJ : ContDiffOn ℝ (⊤ : ℕ∞) J (Set.Ioo 0 1) :=
    CPhysWindowSmooth145.coefficients.1.neg.mul
      (Complex.reCLM.contDiff.comp_contDiffOn hsum)
  have hdJ : ContinuousOn (deriv J) (Set.Ioo 0 1) :=
    hJ.continuousOn_deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_top)
  apply hdJ.congr
  intro h hh
  exact (CPhysSignedBilinearGreenWindow160.current_hasDerivAt
    n g1 g2 hg1 hg2 h hh.1 hh.2).deriv.symm

theorem literal_signed_bilinear_pairing_integrable
    (n : ℤ) (g1 g2 : P) (hg1 : Dn n g1) (hg2 : Dn n g2) :
  let D : ℝ → ℝ := fun h =>
    ((∑ i : Fin 24, star (extend g1 h i) * Tn n g2 h i) -
      (∑ i : Fin 24, star (Tn n g1 h i) * extend g2 h i)).re
  (∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, h ∈ Set.Ioo (0 : ℝ) 1 → |D h| ≤ C) ∧
    IntervalIntegrable D volume (0 : ℝ) 1 := by
  intro D
  obtain ⟨CJ1, hCJ1, hJ1⟩ := CPhysDomainPoleJetBound122.domain_pole_jet_bound n g1 hg1
  obtain ⟨CJ2, hCJ2, hJ2⟩ := CPhysDomainPoleJetBound122.domain_pole_jet_bound n g2 hg2
  obtain ⟨CT1, hCT1, hT1⟩ := domain_unshifted_output_bound n g1 hg1
  obtain ⟨CT2, hCT2, hT2⟩ := domain_unshifted_output_bound n g2 hg2
  let C : ℝ := CJ1 + CT2 + CT1 + CJ2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : ∀ h ∈ Set.Ioo (0 : ℝ) 1, |D h| ≤ C := by
    intro h hh
    have hp := signed_pairing_abs_le (extend g1 h) (extend g2 h) (Tn n g1 h) (Tn n g2 h)
    have he1 := (hJ1 h hh).1
    have he2 := (hJ2 h hh).1
    have ht1 := hT1 h hh
    have ht2 := hT2 h hh
    dsimp only [D, C]
    linarith
  refine ⟨⟨C, hC, hb⟩, ?_⟩
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).2
  have hm : AEStronglyMeasurable D (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (signed_pairing_continuousOn n g1 g2 hg1 hg2).aestronglyMeasurable measurableSet_Ioo
  have hi : Integrable (fun _ : ℝ => C) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    integrable_const C
  apply hi.mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
  simpa only [Real.norm_eq_abs] using hb h hh

end CPhysSignedBilinearPairingIntegrability173

import JMBSupport
import JMBOutput
import CPhysSignedBilinearPairingIntegrability173
set_option autoImplicit false
open scoped BigOperators ContDiff
open KWCPhys363
namespace CPhysOriginalMixedDensityMajorant183
theorem original_common_mixed_density_majorant
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    let g : ℝ → P := fun t => prof v n t;
    let d : ℝ → P := fun t (H : Height) => radialDeriv v n t (H : ℝ);
    let w : ℝ → ℝ → C24 := fun t h => extend (g t) h;
    let dw : ℝ → ℝ → C24 := fun t h => radialDeriv v n t h;
    let z : ℝ → ℝ → C24 := fun t h => Tn n (g t) h - (1 / 2 : ℂ) • w t h;
    let dz : ℝ → ℝ → C24 := fun t h => Tn n (d t) h - (1 / 2 : ℂ) • dw t h;
    let A : ℝ → ℝ → ℝ := fun t h => (∑ i : Fin 24, star (dw t h i) * z t h i).re;
    let B : ℝ → ℝ → ℝ := fun t h => (∑ i : Fin 24, star (w t h i) * dz t h i).re;
    ∃ lo hi C : ℝ, lo < hi ∧ 0 ≤ C ∧
      ∀ t : ℝ, ∀ h ∈ Set.Ioo (0 : ℝ) 1,
        |A t h| ≤ C ∧ |B t h| ≤ C ∧
          ((t < lo ∨ hi < t) → A t h = 0 ∧ B t h = 0) := by
  intro g d w dw z dz A B
  obtain ⟨lo, hi, eps, hlo, heps, hcol, hs⟩ :=
    JMBSupport.original_common_profile_support v hv
  let delta : ℝ := min eps (1/2)
  have hd0 : 0 < delta := lt_min heps (by norm_num)
  have hd1 : delta ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨K0, K1, hK0, hK1, hb⟩ :=
    CPhysOriginalJointCartesianJets183.original_common_compact_cartesian_jet_bound
      v hv n lo hi delta hlo hd0 hd1
  obtain ⟨R, hR, hRbound⟩ := CPhysDomainBnDensityBound125.coefficients_bounded delta hd0
  let J : ℝ := 24 * (K0^2 + K1^2)
  let CF : ℝ := 2 * (24 * K1^2) + 8 * J
  let RX : ℝ := ‖(fun i k => X i k : Fin 24 → Fin 24 → ℝ)‖
  let D : ℝ := 13824 * (8 * RX^2 * J + 8 * R^2 * CF + 4 * R^2 * J) + J
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hext (t h : ℝ) : extend (d t) h = dw t h :=
    CPhysOriginalSpecifiedCartesianDerivatives183.extend_original_radialDeriv v n t h
  have hzero (t : ℝ) (ht : t < lo ∨ hi < t) (h : ℝ) :
      w t h = 0 ∧ dw t h = 0 ∧ z t h = 0 ∧ dz t h = 0 := by
    obtain ⟨hg, hd⟩ := hs n t ht
    have hd' : d t = 0 := hd
    have hw : w t h = 0 := by
      change extend (prof v n t) h = 0
      rw [hg, JMBSupport.extend_zero]
      rfl
    have hdw : dw t h = 0 := by rw [← hext, hd', JMBSupport.extend_zero]; rfl
    refine ⟨hw, hdw, ?_, ?_⟩
    · change Tn n (prof v n t) h - (1/2 : ℂ) • w t h = 0
      rw [hg, JMBSupport.output_zero, hw, smul_zero, sub_zero]
    · change Tn n (d t) h - (1/2 : ℂ) • dw t h = 0
      rw [hd', JMBSupport.output_zero, hdw, smul_zero, sub_zero]
  have hvec (t h : ℝ) (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
      square (w t h) ≤ J ∧ square (dw t h) ≤ J ∧
      square (z t h) ≤ D ∧ square (dz t h) ≤ D := by
    by_cases ht : t ∈ Set.Icc lo hi
    · by_cases hl : h < delta
      · have hlE : h < eps := hl.trans_le (min_le_left _ _)
        have hgcol : ∀ H : Height, (H : ℝ) < eps → g t H = 0 :=
          fun H hH => (hcol n t H hH).1
        have hdcol : ∀ H : Height, (H : ℝ) < eps → d t H = 0 :=
          fun H hH => (hcol n t H hH).2
        have hw := CPhysDomainPoleJetBound122.collar_extend_zero (g t) eps hgcol h hlE
        have hdw := CPhysDomainPoleJetBound122.collar_extend_zero (d t) eps hdcol h hlE
        have hz := CPhysDomainBnDensityBound125.density_collar n (g t) eps hgcol h hlE
        have hdz := CPhysDomainBnDensityBound125.density_collar n (d t) eps hdcol h hlE
        rw [hext] at hdw hdz
        change square (extend (g t) h) ≤ J ∧ square (dw t h) ≤ J ∧
          square (Tn n (g t) h - (1/2 : ℂ) • extend (g t) h) ≤ D ∧
          square (Tn n (d t) h - (1/2 : ℂ) • dw t h) ≤ D
        refine ⟨?_, ?_, hz.le.trans hD, hdz.le.trans hD⟩
        · rw [hw]
          simpa only [square, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
            Finset.sum_const_zero] using hJ
        · rw [hdw]
          simpa only [square, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
            Finset.sum_const_zero] using hJ
      · have hhC : h ∈ Set.Icc delta 1 := ⟨le_of_not_gt hl, hh.2.le⟩
        obtain ⟨hvF, hvE, hdF, hdE⟩ := hb t ht h hhC
        obtain ⟨_, hdic⟩ :=
          CPhysOriginalSpecifiedCartesianDerivatives183.original_specified_cartesian_derivative_dictionary
            v hv n t
        obtain ⟨heF, heE, hhF, hhE, haF, haE⟩ := hdic h hh
        have heE' : extend (d t) h =
            CPhysOriginalRadialDerivativeDomain167.radialWitness v n t ![s h, 0, h] := by
          rw [hext]; exact heE
        obtain ⟨qF, jF, cF⟩ := JMBQuantitative.cartesian_point_bounds n (g t)
          (CPhysOriginalFourierDomain069.average v n t) h K0 K1 hh hK0 hK1
            hvF hdF heF hhF haF
        obtain ⟨qE, jE, cE⟩ := JMBQuantitative.cartesian_point_bounds n (d t)
          (CPhysOriginalRadialDerivativeDomain167.radialWitness v n t) h K0 K1 hh hK0 hK1
            hvE hdE heE' hhE haE
        have bF := JMBOutput.output_bound n (g t) h R RX J CF hh hR hJ hCF
          le_rfl (hRbound h hhC) qF jF cF
        have bE := JMBOutput.output_bound n (d t) h R RX J CF hh hR hJ hCF
          le_rfl (hRbound h hhC) qE jE cE
        rw [hext] at qE bE
        exact ⟨qF, qE, bF, bE⟩
    · have htout : t < lo ∨ hi < t := by
        by_cases hlt : t < lo
        · exact Or.inl hlt
        · exact Or.inr (lt_of_not_ge (fun hhi => ht ⟨le_of_not_gt hlt, hhi⟩))
      obtain ⟨hw, hdw, hz, hdz⟩ := hzero t htout h
      rw [hw, hdw, hz, hdz]
      simpa only [square, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero] using And.intro hJ (And.intro hJ (And.intro hD hD))
  refine ⟨lo, hi, J + D, hlo, add_nonneg hJ hD, ?_⟩
  intro t h hh
  obtain ⟨hw, hdw, hz, hdz⟩ := hvec t h hh
  refine ⟨?_, ?_, ?_⟩
  · exact (Complex.abs_re_le_norm _).trans
      ((CPhysSignedBilinearPairingIntegrability173.pairing_norm_le (dw t h) (z t h)).trans
        (add_le_add hdw hz))
  · exact (Complex.abs_re_le_norm _).trans
      ((CPhysSignedBilinearPairingIntegrability173.pairing_norm_le (w t h) (dz t h)).trans
        (add_le_add hw hdz))
  · intro ht
    obtain ⟨hw0, hdw0, _, _⟩ := hzero t ht h
    simp [A, B, hw0, hdw0]
end CPhysOriginalMixedDensityMajorant183

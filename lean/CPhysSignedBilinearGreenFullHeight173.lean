import CPhysSignedBilinearPairingIntegrability173
import CPhysSignedBilinearGreenWindow160
import CPhysDomainPoleJetBound122

set_option autoImplicit false
open MeasureTheory Filter KWCPhys363
open scoped BigOperators Matrix Topology
namespace CPhysSignedBilinearGreenFullHeight173

/-- The literal X preserves the sum of coordinate squares, not just a Pi norm. -/
theorem square_mv_X (v : C24) : square (mv X v) = square v := by
  rw [CPhysLiteralOutputSquare140.mv_eq_mulVec,
    CPhysLiteralOutputSquare140.square_mulVec,
    CPhysLiteralOutputSquare140.lift_X_unitary, Matrix.one_mulVec,
    CPhysLiteralOutputSquare140.square_eq]

/-- Uniform boundedness of the unweighted pairing allows compatible nonzero pole traces. -/
theorem current_pole_limit
    (n : ℤ) (g1 g2 : P) (hg1 : Dn n g1) (hg2 : Dn n g2) :
    Tendsto (fun h : ℝ => (-s h) * (∑ i : Fin 24,
      star (extend g1 h i) * mv X (extend g2 h) i).re)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨C1, hC1, hb1⟩ := CPhysDomainPoleJetBound122.domain_pole_jet_bound n g1 hg1
  obtain ⟨C2, hC2, hb2⟩ := CPhysDomainPoleJetBound122.domain_pole_jet_bound n g2 hg2
  have hs : Tendsto s (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hc : Continuous s := Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_id.pow 2))
    have ht : Tendsto s (𝓝 (1 : ℝ)) (𝓝 (s 1)) := hc.continuousAt.tendsto
    simpa [s, p] using ht.mono_left (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have hbound : ∀ᶠ h : ℝ in 𝓝[<] (1 : ℝ),
      |(-s h) * (∑ i : Fin 24, star (extend g1 h i) * mv X (extend g2 h) i).re|
        ≤ s h * (C1 + C2) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with h hh
    have hp := CPhysSignedBilinearPairingIntegrability173.pairing_norm_le
      (extend g1 h) (mv X (extend g2 h))
    rw [square_mv_X] at hp
    have hr := Complex.abs_re_le_norm
      (∑ i : Fin 24, star (extend g1 h i) * mv X (extend g2 h) i)
    have hv1 := (hb1 h hh).1
    have hv2 := (hb2 h hh).1
    have hq : |(∑ i : Fin 24, star (extend g1 h i) * mv X (extend g2 h) i).re|
        ≤ C1 + C2 := by linarith
    rw [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ s h from Real.sqrt_nonneg (p h))]
    exact mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg (p h))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun h => abs_nonneg _) hbound
    (by simpa using hs.mul_const (C1 + C2))

theorem literal_signed_bilinear_green_full_height
    (n : ℤ) (g1 g2 : P) (hg1 : Dn n g1) (hg2 : Dn n g2) :
  let D : ℝ → ℝ := fun h =>
    ((∑ i : Fin 24, star (extend g1 h i) * Tn n g2 h i) -
      (∑ i : Fin 24, star (Tn n g1 h i) * extend g2 h i)).re
  (∫ h in (0 : ℝ)..1, D h) = 0 := by
  intro D
  let J : ℝ → ℝ := fun h => (-s h) *
    (∑ i : Fin 24, star (extend g1 h i) * mv X (extend g2 h) i).re
  have hint : IntervalIntegrable D volume (0 : ℝ) 1 :=
    (CPhysSignedBilinearPairingIntegrability173.literal_signed_bilinear_pairing_integrable
      n g1 g2 hg1 hg2).2
  obtain ⟨ε1, hε1, hc1⟩ := hg1.2
  obtain ⟨ε2, hε2, hc2⟩ := hg2.2
  let δ : ℝ := min ε1 (min ε2 1)
  let b : ℝ := δ / 2
  have hδ : 0 < δ := lt_min hε1 (lt_min hε2 (by norm_num))
  have hb : 0 < b := by dsimp [b]; positivity
  have hbδ : b < δ := by dsimp [b]; linarith
  have hbε1 : b < ε1 := hbδ.trans_le (min_le_left _ _)
  have hbε2 : b < ε2 := hbδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hb1 : b < 1 := hbδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have he1 : ∀ h : ℝ, h ≤ b → extend g1 h = 0 := fun h hh =>
    CPhysDomainPoleJetBound122.collar_extend_zero g1 ε1 hc1 h (hh.trans_lt hbε1)
  have he2 : ∀ h : ℝ, h ≤ b → extend g2 h = 0 := fun h hh =>
    CPhysDomainPoleJetBound122.collar_extend_zero g2 ε2 hc2 h (hh.trans_lt hbε2)
  have hJb : J b = 0 := by
    dsimp only [J]
    rw [he1 b le_rfl]
    simp
  have hcollar : (∫ h in (0 : ℝ)..b, D h) = 0 := by
    calc
      _ = ∫ _h in (0 : ℝ)..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro h hh
        rw [Set.uIcc_of_le hb.le] at hh
        dsimp only [D]
        rw [he1 h hh.2, he2 h hh.2]
        simp
      _ = 0 := by simp
  have hprim : ContinuousOn (fun c : ℝ => ∫ h in b..c, D h) (Set.uIcc (0 : ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval' hint (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ⟨hb.le, hb1.le⟩)
  have hlim : Tendsto (fun c : ℝ => ∫ h in b..c, D h)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ h in b..1, D h)) := by
    apply (hprim 1 (by simp)).tendsto.mono_left
    apply nhdsWithin_le_of_mem
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with c hc
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ⟨hc.1.le, hc.2.le⟩
  have heq : (fun c : ℝ => ∫ h in b..c, D h) =ᶠ[𝓝[<] (1 : ℝ)] J := by
    filter_upwards [Ioo_mem_nhdsLT hb1] with c hc
    have hw := CPhysSignedBilinearGreenWindow160.literal_signed_bilinear_green_window
      n g1 g2 hg1 hg2 b c hb hc.1 hc.2
    change (∫ h in b..c, D h) = J c - J b at hw
    simpa only [hJb, sub_zero] using hw
  have hfull : (∫ h in b..1, D h) = 0 :=
    tendsto_nhds_unique hlim ((current_pole_limit n g1 g2 hg1 hg2).congr' heq.symm)
  have hab : IntervalIntegrable D volume (0 : ℝ) b := hint.mono_set (by
    rw [Set.uIcc_of_le hb.le, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro h hh; exact ⟨hh.1, hh.2.trans hb1.le⟩)
  have hbc : IntervalIntegrable D volume b 1 := hint.mono_set (by
    rw [Set.uIcc_of_le hb1.le, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro h hh; exact ⟨hb.le.trans hh.1, hh.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals hab hbc, hcollar, hfull, add_zero]

end CPhysSignedBilinearGreenFullHeight173

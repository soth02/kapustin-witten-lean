import CPhysOriginalRadialCrossCancellation106
import CPhysOriginalFourierCompactBounds099
import CPhysOriginalRadialJointContinuity113
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace CPhysOriginalRadialHeightFubini113

theorem original_radial_pairing_height_integral_zero
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    let J : ℝ × ℝ → ℝ := fun th =>
      (∑ k : Fin 24,
        starRingEnd ℂ (KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2 k) *
          KWCPhys363.radialDeriv v n th.1 th.2 k).re
    Integrable J ((volume : Measure ℝ).prod
        ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) ∧
      (∫ th, J th ∂((volume : Measure ℝ).prod
        ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))) = 0 := by
  dsimp only
  let J : ℝ × ℝ → ℝ := fun th =>
    (∑ k : Fin 24,
      starRingEnd ℂ (KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2 k) *
        KWCPhys363.radialDeriv v n th.1 th.2 k).re
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (0 : ℝ) 1
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod
    ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))
  have hU : MeasurableSet U := MeasurableSet.univ.prod measurableSet_Ioo
  have hμ : μ = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict U := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ)) Set.univ (Set.Ioo (0 : ℝ) 1))
  have hE : ContinuousOn
      (fun th : ℝ × ℝ => KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2) U :=
    (CPhysOriginalFourierJointInterior093.original_profile_joint_interior_contDiffOn
      v hv n).continuousOn
  have hR : ContinuousOn
      (fun th : ℝ × ℝ => KWCPhys363.radialDeriv v n th.1 th.2) U :=
    CPhysOriginalRadialJointContinuity113.original_radialDeriv_joint_continuousOn v hv n
  have hJ : ContinuousOn J U := by
    have hs : ContinuousOn (fun th : ℝ × ℝ =>
        ∑ k : Fin 24,
          starRingEnd ℂ (KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2 k) *
            KWCPhys363.radialDeriv v n th.1 th.2 k) U := by
      exact continuousOn_finset_sum _ (fun k _ =>
        ((continuous_apply k).comp_continuousOn hE).star.mul
          ((continuous_apply k).comp_continuousOn hR))
    simpa only [J, Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.continuous.comp_continuousOn hs
  have hmeas : AEStronglyMeasurable J μ := by
    rw [hμ]
    exact hJ.aestronglyMeasurable hU
  obtain ⟨lo, hi, eps, hlohi, heps, hsupport⟩ :=
    CPhysOriginalFourierSupport079.original_profile_common_support v hv
  obtain ⟨C, hC, hbound⟩ :=
    CPhysOriginalFourierCompactBounds099.original_profile_radial_bounded_on_compact
      v hv n lo hi hlohi
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hzero (th : ℝ × ℝ) (hth : th ∈ U)
      (ht : th.1 ∉ Set.Icc lo hi) : J th = 0 := by
    have hh : th.2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨hth.2.1, hth.2.2.le⟩
    have hout : th.1 < lo ∨ hi < th.1 := by
      simpa only [Set.mem_Icc, not_and_or, not_le] using ht
    have hz := hsupport n th.1 ⟨th.2, hh⟩
      (hout.elim Or.inl (fun h => Or.inr (Or.inl h)))
    simp [J, KWCPhys363.extend, dif_pos hh, hz]
  have hb (th : ℝ × ℝ) (hth : th ∈ U) (ht : th.1 ∈ Set.Icc lo hi) :
      ‖J th‖ ≤ 24 * C ^ 2 := by
    have hh : th.2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨hth.2.1, hth.2.2.le⟩
    have hp := hbound th.1 ht ⟨th.2, hh⟩
    dsimp only [J]
    simp only [KWCPhys363.extend, dif_pos hh]
    calc
      _ ≤ ‖∑ k : Fin 24, starRingEnd ℂ (KWCPhys363.prof v n th.1 ⟨th.2, hh⟩ k) *
          KWCPhys363.radialDeriv v n th.1 th.2 k‖ := by
            exact Complex.abs_re_le_norm _
      _ ≤ ∑ k : Fin 24, ‖starRingEnd ℂ (KWCPhys363.prof v n th.1 ⟨th.2, hh⟩ k) *
          KWCPhys363.radialDeriv v n th.1 th.2 k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 24, C * C := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul]
        simp only [Complex.norm_conj]
        exact mul_le_mul ((norm_le_pi_norm _ k).trans hp.1)
          ((norm_le_pi_norm _ k).trans hp.2) (norm_nonneg _) hC0
      _ = 24 * C ^ 2 := by simp; ring
  let B : Set (ℝ × ℝ) := Set.Icc lo hi ×ˢ Set.univ
  have hB : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
  have hfinite : μ B < ⊤ := by
    dsimp only [μ, B]
    rw [Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top
      ((measure_mono Set.Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top)
  have hg : Integrable (B.indicator (fun _ : ℝ × ℝ => (24 * C ^ 2 : ℝ))) μ :=
    (integrableOn_const.mpr (Or.inr hfinite)).integrable_indicator hB
  have hint : Integrable J μ := by
    apply hg.mono' hmeas
    rw [hμ]
    filter_upwards [ae_restrict_mem hU] with th hth
    by_cases ht : th.1 ∈ Set.Icc lo hi
    · simpa only [Set.indicator_of_mem (show th ∈ B from ⟨ht, Set.mem_univ _⟩)]
        using hb th hth ht
    · rw [hzero th hth ht, norm_zero,
        Set.indicator_of_not_mem (show th ∉ B from fun h => ht h.1)]
  refine ⟨hint, ?_⟩
  rw [integral_prod_symm J hint]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
  have hlegal : h ∈ Set.Ioc (0 : ℝ) 1 := ⟨hh.1, hh.2.le⟩
  have hz := (CPhysOriginalRadialCrossCancellation106.original_radial_pairing_integrable_and_integral_zero
    v hv n ⟨h, hlegal⟩).2
  simpa only [J, KWCPhys363.extend, dif_pos hlegal] using hz

end CPhysOriginalRadialHeightFubini113

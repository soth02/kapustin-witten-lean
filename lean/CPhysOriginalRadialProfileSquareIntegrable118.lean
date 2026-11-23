import CPhysOriginalRadialJointContinuity113
import CPhysOriginalFourierCompactBounds099
import CPhysOriginalFourierSupport079
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
open MeasureTheory
namespace CPhysOriginalRadialProfileSquareIntegrable118

theorem square_nonneg (w : KWCPhys363.C24) : 0 ≤ KWCPhys363.square w := by
  exact Finset.sum_nonneg (fun k _ => sq_nonneg ‖w k‖)

theorem square_le_of_norm_le (w : KWCPhys363.C24) (C : ℝ)
    (hC : 0 ≤ C) (hw : ‖w‖ ≤ C) : KWCPhys363.square w ≤ 24 * C ^ 2 := by
  unfold KWCPhys363.square
  calc
    _ ≤ ∑ _k : Fin 24, C ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      have hk : ‖w k‖ ≤ C := (norm_le_pi_norm w k).trans hw
      nlinarith [norm_nonneg (w k)]
    _ = 24 * C ^ 2 := by simp

theorem continuous_square : Continuous KWCPhys363.square := by
  unfold KWCPhys363.square
  exact continuous_finset_sum _ (fun k _ => (continuous_apply k).norm.pow 2)

theorem profile_and_radial_zero_off_window
    (v : KWA3StaticSlices.SliceCorrection) (n : ℤ) (lo hi : ℝ)
    (hs : ∀ t : ℝ, t ∉ Set.Icc lo hi → KWCPhys363.prof v n t = 0)
    (t h : ℝ) (ht : t ∉ Set.Icc lo hi) :
    KWCPhys363.extend (KWCPhys363.prof v n t) h = 0 ∧
      KWCPhys363.radialDeriv v n t h = 0 := by
  have hext (u : ℝ) (hu : u ∉ Set.Icc lo hi) :
      KWCPhys363.extend (KWCPhys363.prof v n u) h = 0 := by
    rw [hs u hu]
    simp [KWCPhys363.extend]
  refine ⟨hext t ht, ?_⟩
  ext k
  have he : (fun u : ℝ => KWCPhys363.extend (KWCPhys363.prof v n u) h k)
      =ᶠ[nhds t] (fun _ : ℝ => (0 : ℂ)) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with u hu
    exact congrFun (hext u hu) k
  change deriv (fun u : ℝ => KWCPhys363.extend (KWCPhys363.prof v n u) h k) t = 0
  rw [he.deriv_eq]
  simp

theorem original_radial_and_profile_square_integrable
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    Integrable
        (fun th : ℝ × ℝ =>
          KWCPhys363.square (KWCPhys363.radialDeriv v n th.1 th.2))
        ((volume : Measure ℝ).prod
          ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) ∧
      Integrable
        (fun th : ℝ × ℝ =>
          KWCPhys363.square
            (KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2))
        ((volume : Measure ℝ).prod
          ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod
    ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (0 : ℝ) 1
  have hU : MeasurableSet U := MeasurableSet.univ.prod measurableSet_Ioo
  have hμ : μ = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict U := by
    simpa [μ, U] using
      (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        Set.univ (Set.Ioo (0 : ℝ) 1))
  obtain ⟨lo, hi, eps, hlohi, _heps, hs⟩ :=
    CPhysOriginalFourierSupport079.original_profile_common_support v hv
  obtain ⟨C, hC1, hC⟩ :=
    CPhysOriginalFourierCompactBounds099.original_profile_radial_bounded_on_compact
      v hv n lo hi hlohi
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have hprof : ∀ t : ℝ, t ∉ Set.Icc lo hi → KWCPhys363.prof v n t = 0 := by
    intro t ht
    funext h
    apply hs n t h
    by_cases hlo : lo ≤ t
    · exact Or.inr (Or.inl (lt_of_not_ge (fun hhi => ht ⟨hlo, hhi⟩)))
    · exact Or.inl (lt_of_not_ge hlo)
  let B : Set (ℝ × ℝ) := Set.Icc lo hi ×ˢ Set.univ
  have hB : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
  have hfin : μ B < ⊤ := by
    simp [μ, B, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo]
  have hbound : Integrable (B.indicator (fun _ : ℝ × ℝ => 24 * C ^ 2)) μ :=
    (integrableOn_const.mpr (Or.inr hfin)).integrable_indicator hB
  have key (F : ℝ × ℝ → KWCPhys363.C24)
      (hc : ContinuousOn F U)
      (hz : ∀ th : ℝ × ℝ, th.1 ∉ Set.Icc lo hi → F th = 0)
      (hb : ∀ th ∈ U, th.1 ∈ Set.Icc lo hi → ‖F th‖ ≤ C) :
      Integrable (fun th => KWCPhys363.square (F th)) μ := by
    have hm : AEStronglyMeasurable (fun th => KWCPhys363.square (F th)) μ := by
      rw [hμ]
      exact (continuous_square.comp_continuousOn hc).aestronglyMeasurable hU
    apply hbound.mono' hm
    have hae : ∀ᵐ th ∂μ, th ∈ U := by
      rw [hμ]
      exact self_mem_ae_restrict hU
    filter_upwards [hae] with th hth
    rw [Real.norm_eq_abs, abs_of_nonneg (square_nonneg _)]
    by_cases ht : th.1 ∈ Set.Icc lo hi
    · rw [Set.indicator_of_mem (show th ∈ B from ⟨ht, Set.mem_univ _⟩)]
      exact square_le_of_norm_le _ C hC0 (hb th hth ht)
    · rw [hz th ht, Set.indicator_of_not_mem (show th ∉ B from fun h => ht h.1)]
      simp [KWCPhys363.square]
  refine ⟨key _
    (CPhysOriginalRadialJointContinuity113.original_radialDeriv_joint_continuousOn v hv n)
    (fun th ht => (profile_and_radial_zero_off_window v n lo hi hprof th.1 th.2 ht).2)
    (fun th hth ht => (hC th.1 ht ⟨th.2, hth.2.1, hth.2.2.le⟩).2), ?_⟩
  apply key _
    (CPhysOriginalFourierJointInterior093.original_profile_joint_interior_contDiffOn v hv n).continuousOn
    (fun th ht => (profile_and_radial_zero_off_window v n lo hi hprof th.1 th.2 ht).1)
  intro th hth ht
  have hh : th.2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨hth.2.1, hth.2.2.le⟩
  simpa only [KWCPhys363.extend, dif_pos hh] using (hC th.1 ht ⟨th.2, hh⟩).1

end CPhysOriginalRadialProfileSquareIntegrable118

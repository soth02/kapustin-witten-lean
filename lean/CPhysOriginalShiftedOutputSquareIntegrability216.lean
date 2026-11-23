import CPhysOriginalMixedDensityProductIntegrability183
import CPhysOriginalRadialProfileSquareIntegrable118
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal
open KWCPhys363
namespace CPhysOriginalShiftedOutputSquareIntegrability216

/-- Scalar continuity of the shifted angular output square on the strict strip. -/
theorem shifted_square_continuousOn
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    ContinuousOn
      (fun th : ℝ × ℝ => square
        (Tn n (prof v n th.1) th.2 -
          (1 / 2 : ℂ) • extend (prof v n th.1) th.2))
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨hw, _hdw, hhg, _hhd, hag, _had⟩ := JPIContinuity.original_joint_values_and_jets v hv n
  have hTg := JPIOutputContinuity.output_continuousOn n (fun t => prof v n t) hw hhg hag
  have hz : ContinuousOn
      (fun th : ℝ × ℝ => Tn n (prof v n th.1) th.2 -
        (1 / 2 : ℂ) • extend (prof v n th.1) th.2)
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) :=
    hTg.sub (continuousOn_const.smul hw)
  exact CPhysOriginalRadialProfileSquareIntegrable118.continuous_square.comp_continuousOn hz

/-- One nonnegative ceiling on the strict strip and vanishing outside one time window,
both chosen before `t,h` from the SAME `v,hv,n`. -/
theorem shifted_square_strip_bound
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    ∃ lo hi D : ℝ, lo < hi ∧ 0 ≤ D ∧
      ∀ t : ℝ, ∀ h ∈ Set.Ioo (0 : ℝ) 1,
        square (Tn n (prof v n t) h - (1 / 2 : ℂ) • extend (prof v n t) h) ≤ D ∧
          ((t < lo ∨ hi < t) →
            Tn n (prof v n t) h - (1 / 2 : ℂ) • extend (prof v n t) h = 0) := by
  let g : ℝ → P := fun t => prof v n t
  let d : ℝ → P := fun t (H : Height) => radialDeriv v n t (H : ℝ)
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
  have hzero (t : ℝ) (ht : t < lo ∨ hi < t) (h : ℝ) :
      Tn n (prof v n t) h - (1 / 2 : ℂ) • extend (prof v n t) h = 0 := by
    obtain ⟨hg, _⟩ := hs n t ht
    rw [hg, JMBSupport.output_zero, JMBSupport.extend_zero]
    simp only [Pi.zero_apply, smul_zero, sub_zero]
  refine ⟨lo, hi, D, hlo, hD, ?_⟩
  intro t h hh
  refine ⟨?_, fun ht => hzero t ht h⟩
  by_cases ht : t ∈ Set.Icc lo hi
  · by_cases hl : h < delta
    · have hlE : h < eps := hl.trans_le (min_le_left _ _)
      have hgcol : ∀ H : Height, (H : ℝ) < eps → g t H = 0 :=
        fun H hH => (hcol n t H hH).1
      have hz := CPhysDomainBnDensityBound125.density_collar n (g t) eps hgcol h hlE
      exact hz.le.trans hD
    · have hhC : h ∈ Set.Icc delta 1 := ⟨le_of_not_gt hl, hh.2.le⟩
      obtain ⟨hvF, _hvE, hdF, _hdE⟩ := hb t ht h hhC
      obtain ⟨_, hdic⟩ :=
        CPhysOriginalSpecifiedCartesianDerivatives183.original_specified_cartesian_derivative_dictionary
          v hv n t
      obtain ⟨heF, _heE, hhF, _hhE, haF, _haE⟩ := hdic h hh
      obtain ⟨qF, jF, cF⟩ := JMBQuantitative.cartesian_point_bounds n (g t)
        (CPhysOriginalFourierDomain069.average v n t) h K0 K1 hh hK0 hK1
          hvF hdF heF hhF haF
      exact JMBOutput.output_bound n (g t) h R RX J CF hh hR hJ hCF
        le_rfl (hRbound h hhC) qF jF cF
  · have htout : t < lo ∨ hi < t := by
      by_cases hlt : t < lo
      · exact Or.inl hlt
      · exact Or.inr (lt_of_not_ge (fun hhi => ht ⟨le_of_not_gt hlt, hhi⟩))
    rw [hzero t htout h]
    simpa only [square, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero] using hD

theorem original_shifted_output_square_product_integrable
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    Integrable
      (fun th : ℝ × ℝ => square
        (Tn n (prof v n th.1) th.2 -
          (1 / 2 : ℂ) • extend (prof v n th.1) th.2))
      ((volume : Measure ℝ).prod
        (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  obtain ⟨lo, hi, D, _hlo, _hD, hb⟩ := shifted_square_strip_bound v hv n
  refine JPIIntegrability.integrable_of_strip_bound _ lo hi D
    (shifted_square_continuousOn v hv n) ?_ ?_
  · intro t h hh
    rw [abs_of_nonneg (CPhysOriginalRadialProfileSquareIntegrable118.square_nonneg _)]
    exact (hb t h hh).1
  · intro t h hh ht
    change square (Tn n (prof v n t) h - (1 / 2 : ℂ) • extend (prof v n t) h) = 0
    rw [(hb t h hh).2 ht]
    simp only [square, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero]

end CPhysOriginalShiftedOutputSquareIntegrability216

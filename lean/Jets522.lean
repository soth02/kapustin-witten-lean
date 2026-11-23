import Approx517
import Jets517
set_option autoImplicit false
noncomputable section
namespace KWSmooth522
open KWCoordinateLaplacian MeasureTheory ContinuousLinearMap Metric Set KWSmooth517
open scoped Convolution ContDiff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem compact_modulus (f : Point → F) (hf : Continuous f)
    (K : Set Point) (hK : IsCompact K) (eta : ℝ) (he : 0 < eta) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ y, dist y x < r → dist (f y) (f x) ≤ eta := by
  have hu : UniformContinuousOn f (cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨d, hd, hm⟩ := Metric.uniformContinuousOn_iff.mp hu eta he
  refine ⟨min 1 d, lt_min one_pos hd, ?_⟩
  intro x hx y hy
  exact (hm y (mem_cthickening_of_dist_le _ x _ _ hx (lt_min_iff.mp hy).1.le)
    x (self_subset_cthickening _ hx) (lt_min_iff.mp hy).2).le

theorem precomp_smul :
    ((lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)).precompR (𝕜 := ℝ) Point = lsmul ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro B
  exact ContinuousLinearMap.ext (fun x => rfl)

theorem one_radius_jets (g : Point → ℝ) (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (K : Set Point) (hK : IsCompact K) (eta : ℝ) (he : 0 < eta) :
    ∃ phi : ContDiffBump (0 : Point),
      let w := smoothValue (mu := (Measure.addHaar : Measure Point)) phi g
      (∀ x ∈ K, ‖w x - g x‖ ≤ eta) ∧
      (∀ x ∈ K, ‖fderiv ℝ w x - fderiv ℝ g x‖ ≤ eta) ∧
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ g) x‖ ≤ eta) := by
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hg2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ g)) := hg1.fderiv_right (by norm_num)
  obtain ⟨r0, hr0, h0⟩ := compact_modulus g hg.continuous K hK eta he
  obtain ⟨r1, hr1, h1⟩ := compact_modulus (fderiv ℝ g) hg1.continuous K hK eta he
  obtain ⟨r2, hr2, h2⟩ := compact_modulus (fderiv ℝ (fderiv ℝ g)) hg2.continuous K hK eta he
  let r := min r0 (min r1 r2)
  have hr : 0 < r := lt_min hr0 (lt_min hr1 hr2)
  let phi : ContDiffBump (0 : Point) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have hp0 : phi.rOut ≤ r0 := min_le_left _ _
  have hp1 : phi.rOut ≤ r1 := (min_le_right _ _).trans (min_le_left _ _)
  have hp2 : phi.rOut ≤ r2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨phi, ?_, ?_, ?_⟩
  · intro x hx
    exact normed_error phi g hg.continuous.aestronglyMeasurable x eta he.le
      (fun y hy => h0 x hx y (hy.trans_le hp0))
  · intro x hx
    change ‖fderiv ℝ (normed phi (Measure.addHaar : Measure Point) ⋆[lsmul ℝ ℝ, (Measure.addHaar : Measure Point)] g) x - _‖ ≤ eta
    rw [convolution_fderiv _ _ (continuous_normed phi).locallyIntegrable (hg.of_le (by norm_num)) hc, precomp_smul]
    exact normed_error phi _ hg1.continuous.aestronglyMeasurable x eta he.le
      (fun y hy => h1 x hx y (hy.trans_le hp1))
  · intro x hx
    change ‖fderiv ℝ (fderiv ℝ (normed phi (Measure.addHaar : Measure Point) ⋆[lsmul ℝ ℝ, (Measure.addHaar : Measure Point)] g)) x - _‖ ≤ eta
    rw [convolution_second_fderiv _ _ (continuous_normed phi).locallyIntegrable hg hc, precomp_smul, precomp_smul]
    exact normed_error phi _ hg2.continuous.aestronglyMeasurable x eta he.le
      (fun y hy => h2 x hx y (hy.trans_le hp2))

theorem norm_jet_zero_sub (f g : Point → F) (x : Point) :
    ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖ = ‖f x - g x‖ := by
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]

theorem norm_jet_succ_sub (f g : Point → F) (x : Point) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) f x - iteratedFDeriv ℝ (n+1) g x‖ =
    ‖iteratedFDeriv ℝ n (fderiv ℝ f) x - iteratedFDeriv ℝ n (fderiv ℝ g) x‖ := by
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  simpa only [dist_eq_norm] using (continuousMultilinearCurryRightEquiv' ℝ n Point F).symm.isometry.dist_eq
    (iteratedFDeriv ℝ n (fderiv ℝ f) x) (iteratedFDeriv ℝ n (fderiv ℝ g) x)

theorem global_c2_approximation (g : Point → ℝ) (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (K : Set Point) (hK : IsCompact K) (eta : ℝ) (he : 0 < eta) :
    ∃ w : Point → ℝ, ContDiff ℝ ∞ w ∧ ∀ x ∈ K, ∀ j : ℕ, j ≤ 2 →
      ‖iteratedFDeriv ℝ j w x - iteratedFDeriv ℝ j g x‖ ≤ eta := by
  obtain ⟨phi, h0, h1, h2⟩ := one_radius_jets g hg hc K hK eta he
  refine ⟨smoothValue (mu := (Measure.addHaar : Measure Point)) phi g,
    smoothValue_smooth phi g hg.continuous.locallyIntegrable, ?_⟩
  intro x hx j hj
  interval_cases j
  · simpa only [norm_jet_zero_sub] using h0 x hx
  · simpa only [norm_jet_succ_sub, norm_jet_zero_sub] using h1 x hx
  · simpa only [norm_jet_succ_sub, norm_jet_zero_sub] using h2 x hx
end KWSmooth522

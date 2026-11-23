import Input1FourierComponents
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

set_option autoImplicit false
noncomputable section
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure MeasureTheory
open scoped FourierTransform
namespace Input1FourierMomentWeights

private theorem compare_frequency :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ w : Space, 1 + ‖w‖ ≤ K * (1 + ‖freq w‖) := by
  let K := max 1 ‖raw.symm.toContinuousLinearMap‖
  have hK : 1 ≤ K := le_max_left .. 
  refine ⟨K,hK,?_⟩
  intro w
  have h := raw.symm.toContinuousLinearMap.le_opNorm (raw w)
  have hw : ‖w‖ ≤ K * ‖raw w‖ :=
    (by simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
          using h : ‖w‖ ≤ ‖raw.symm.toContinuousLinearMap‖ * ‖raw w‖).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  have hf : ‖raw w‖ ≤ ‖freq w‖ := by
    rw [freq, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [Real.pi_pos])]
    have H := mul_le_mul_of_nonneg_right Real.two_le_pi (norm_nonneg (raw w))
    linarith [norm_nonneg (raw w)]
  calc
    1+‖w‖ ≤ K+K*‖raw w‖ := add_le_add hK hw
    _ ≤ K*(1+‖freq w‖) := by
      rw [mul_add, mul_one]
      gcongr

/-- Every ordinary Euclidean Fourier moment of the localized component is integrable.
The factor 2π and the imaginary part phase are supplied by the Fourier transform itself. -/
theorem weighted {m : ℕ} (f : SpatialPoint → Fiber m) (χ : SpatialPoint → ℝ)
    (hL : ∀ K : Set SpatialPoint, IsCompact K → K ⊆ spatialH →
      MemLp f 2 (spatialMeasure.restrict K))
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ spatialH)
    (rapid : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ θ,
      (1 + ‖ξ‖)^k * ‖moment f χ ξ θ‖ ≤ C) (i : Fin m) :
    Integrable (component f χ i) ∧ ∀ n : ℕ,
      Integrable (fun w : Space => ‖w‖^n * ‖𝓕 (component f χ i) w‖) := by
  have h := localized_integrable f χ hL hχ hc hs
  have hf := component_integrable f χ h i
  refine ⟨hf,?_⟩
  intro n
  let N := n+4
  obtain ⟨C,hC,hM⟩ := rapid N
  obtain ⟨K,hK,hw⟩ := compare_frequency
  have hK0 : 0 ≤ K := by linarith
  have hpow (w : Space) : (1+‖w‖)^N * ‖𝓕 (component f χ i) w‖ ≤ K^N * (2*C) := by
    obtain ⟨hRe,hIm⟩ := fourier_parts f χ hs h i w
    have part (θ : ℝ) : (1+‖freq w‖)^N * |moment f χ (freq w) θ i| ≤ C := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hM (freq w) θ)
      exact PiLp.norm_apply_le (moment f χ (freq w) θ) i
    have hn := Complex.norm_le_abs_re_add_abs_im (𝓕 (component f χ i) w)
    rw [hRe, hIm] at hn
    calc
      _ ≤ (K*(1+‖freq w‖))^N * ‖𝓕 (component f χ i) w‖ := by gcongr; exact hw w
      _ = K^N * ((1+‖freq w‖)^N * ‖𝓕 (component f χ i) w‖) := by rw [mul_pow, mul_assoc]
      _ ≤ K^N * ((1+‖freq w‖)^N * (|moment f χ (freq w) 0 i| + |moment f χ (freq w) (-(Real.pi/2)) i|)) := by gcongr
      _ ≤ _ := by rw [mul_add, two_mul]; gcongr <;> apply part
  have hint : Integrable (fun w : Space => (1+‖w‖)^(-(4:ℝ))) volume :=
    integrable_one_add_norm (by norm_num : (Module.finrank ℝ Space : ℝ) < 4)
  have hfourier : Continuous (𝓕 (component f χ i)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
  apply (hint.const_mul (K^N*(2*C))).mono' ((continuous_norm.pow n).mul hfourier.norm).aestronglyMeasurable
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (by positivity)]
  rw [show (4 : ℝ) = (↑(4:ℕ) : ℝ) from rfl, Real.rpow_natCast]
  have hp : 0 < (1+‖w‖)^4 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  calc
    _ ≤ ((1+‖w‖)^n * ‖𝓕 (component f χ i) w‖) * (1+‖w‖)^4 := by gcongr; linarith
    _ = (1+‖w‖)^N * ‖𝓕 (component f χ i) w‖ := by rw [show N=n+4 from rfl, pow_add]; ring
    _ ≤ _ := hpow w

end Input1FourierMomentWeights
#print axioms Input1FourierMomentWeights.weighted

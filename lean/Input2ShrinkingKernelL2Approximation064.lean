import Input2FullVolumeConvolutionL2Bounds095
import Input2FullVolumeL2TranslationContinuity063
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology ENNReal ContDiff
namespace Input2ShrinkingKernelL2Approximation064
open KWSeamm280 KWSzaHtail258

theorem shrinking_kernel_l2_approximation
    (g : X3 → CValue) (hg : MemLp g 2 (volume : Measure X3))
    (eps : ℕ → ℝ) (heps : ∀ n, 0 < eps n)
    (heps0 : Tendsto eps atTop (𝓝 (0 : ℝ)))
    (rho : ℕ → X3 → ℝ)
    (hrho : ∀ n, ContDiff ℝ ∞ (rho n))
    (hrhoc : ∀ n, HasCompactSupport (rho n))
    (hrhoi : ∀ n, Integrable (rho n) (volume : Measure X3))
    (hrhon : ∀ n, ∀ y : X3, 0 ≤ rho n y)
    (hrhom : ∀ n, (∫ y, rho n y ∂(volume : Measure X3)) = 1)
    (hrhos : ∀ n, tsupport (rho n) ⊆ Metric.closedBall (0 : X3) (eps n)) :
    let v : ℕ → X3 → CValue :=
      fun n x => ∫ y, rho n y • g (x - y) ∂(volume : Measure X3)
    (∀ n, MemLp (v n) 2 (volume : Measure X3)) ∧
      Tendsto (fun n => eLpNorm (fun x => v n x - g x) 2
        (volume : Measure X3)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  dsimp only
  have bounds (n : ℕ) :=
    Input2FullVolumeConvolutionL2Bounds095.normalized_convolution_l2_bounds
      g hg (rho n) (hrho n) (hrhoc n) (hrhoi n) (hrhon n) (hrhom n)
  refine ⟨fun n => (bounds n).1, ENNReal.tendsto_nhds_zero.2 ?_⟩
  intro b hb
  have htrans := Input2FullVolumeL2TranslationContinuity063.translation_tendsto_zero g hg
  have hnear := (ENNReal.tendsto_nhds_zero.1 htrans) b hb
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  have hevent : ∀ᶠ n in atTop, eps n < r :=
    (tendsto_order.1 heps0).2 r hr
  filter_upwards [hevent] with n hn
  have hweight (y : X3) :
      ENNReal.ofReal (rho n y) *
          eLpNorm (fun x => g (x - y) - g x) 2 (volume : Measure X3) ^ (2 : ℕ) ≤
        ENNReal.ofReal (rho n y) * b ^ (2 : ℕ) := by
    by_cases hy : y ∈ tsupport (rho n)
    · have hyball := hrhos n hy
      have hydist : dist y (0 : X3) < r := lt_of_le_of_lt hyball hn
      exact mul_le_mul_left' (pow_le_pow_left' (hball hydist) 2) _
    · rw [image_eq_zero_of_nmem_tsupport hy]
      simp
  have hmass : (∫⁻ y, ENNReal.ofReal (rho n y) ∂(volume : Measure X3)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hrhoi n)
      (Eventually.of_forall (hrhon n)), hrhom n]
    simp
  have hsq : eLpNorm
      (fun x => (∫ y, rho n y • g (x - y) ∂(volume : Measure X3)) - g x)
      2 (volume : Measure X3) ^ (2 : ℕ) ≤ b ^ (2 : ℕ) := by
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (rho n y) *
          eLpNorm (fun x => g (x - y) - g x) 2 (volume : Measure X3) ^ (2 : ℕ)
          ∂(volume : Measure X3) := (bounds n).2.2
      _ ≤ ∫⁻ y, ENNReal.ofReal (rho n y) * b ^ (2 : ℕ)
          ∂(volume : Measure X3) := lintegral_mono hweight
      _ = b ^ (2 : ℕ) := by
        rw [lintegral_mul_const _ (hrho n).continuous.measurable.ennreal_ofReal, hmass,
          one_mul]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1
  simpa only [ENNReal.rpow_two] using hsq

end Input2ShrinkingKernelL2Approximation064

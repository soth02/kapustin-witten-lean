import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.Analysis.SpecialFunctions.Integrals
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology
namespace Input2ForwardLebesgue525

lemma forward_bound (f : ℝ → ℝ) (hf : Integrable f) (t h : ℝ) (hh : 0 < h) :
    h⁻¹ * (∫ s in t..t+h, |f s - f t|) ≤
      2 * (⨍ s in Metric.closedBall t h, ‖f s - f t‖) := by
  have hi : IntegrableOn (fun s => |f s - f t|) (Icc (t-h) (t+h)) := by
    exact (hf.integrableOn.sub (integrableOn_const.mpr (Or.inr measure_Icc_lt_top))).norm
  have hm : (∫ s in Ioc t (t+h), |f s - f t|) ≤
      ∫ s in Icc (t-h) (t+h), |f s - f t| := by
    apply setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    exact Filter.Eventually.of_forall (fun s hs => ⟨by linarith [hs.1], hs.2⟩)
  rw [intervalIntegral.integral_of_le (by linarith)]
  rw [setAverage_eq, Real.closedBall_eq_Icc, Real.volume_real_Icc,
    max_eq_left (by linarith : 0 ≤ t+h-(t-h)), smul_eq_mul]
  simp only [Real.norm_eq_abs]
  calc
    _ ≤ h⁻¹ * (∫ s in Icc (t-h) (t+h), |f s - f t|) :=
      mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hh.le)
    _ = _ := by rw [show t+h-(t-h) = 2*h by ring]; field_simp; ring

lemma global_forward (f : ℝ → ℝ) (hf : Integrable f) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun h : ℝ => h⁻¹ * ∫ s in t..t+h, |f s - f t|) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub
    hf.locallyIntegrable] with t ht
  have hc := ht.comp (Besicovitch.tendsto_filterAt volume t)
  have hc2 := hc.const_mul 2
  simp only [mul_zero] at hc2
  apply squeeze_zero' _ _ hc2
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hh))
      (intervalIntegral.integral_nonneg_of_forall (by linarith [show 0 < h from hh]) (fun _ => abs_nonneg _))
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact forward_bound f hf t h hh

lemma local_agreement (a c t : ℝ) (ht : t ∈ Ioo a c) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s ∈ uIcc t (t+h), s ∈ Ioo a c := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (sub_pos.mpr ht.2)).filter_mono nhdsWithin_le_nhds] with h hh hc
  rw [uIcc_of_le (by linarith [show 0 < h from hh])]
  intro s hs
  exact ⟨lt_of_lt_of_le ht.1 hs.1, by linarith [hs.2]⟩

theorem forward_lebesgue_point (a c : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Set.Ioo a c)) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioo a c →
      Tendsto (fun h : ℝ => h⁻¹ * ∫ s in t..t + h, |q s - q t|) (𝓝[>] 0) (𝓝 0) := by
  classical
  let f := (Ioo a c).indicator q
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioo).mpr hq
  filter_upwards [global_forward f hf] with t ht htm
  apply ht.congr'
  filter_upwards [local_agreement a c t htm] with h hh
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  simp only [f, indicator_of_mem (hh s hs), indicator_of_mem htm]
lemma global_average (f : ℝ → ℝ) (hf : Integrable f) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun h : ℝ => h⁻¹ * ∫ s in t..t+h, f s) (𝓝[>] 0) (𝓝 (f t)) := by
  filter_upwards [global_forward f hf] with t ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ ht
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  have heq : h⁻¹ * (∫ s in t..t+h, f s) - f t =
      h⁻¹ * (∫ s in t..t+h, f s - f t) := by
    rw [intervalIntegral.integral_sub hf.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp

  rw [heq, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_integral_norm (f := fun s => f s - f t)
      (by linarith : t ≤ t+h))

theorem forward_average_tendsto (a c : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Set.Ioo a c)) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioo a c →
      Tendsto (fun h : ℝ => h⁻¹ * ∫ s in t..t + h, q s) (𝓝[>] 0) (𝓝 (q t)) := by
  classical
  let f := (Ioo a c).indicator q
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioo).mpr hq
  filter_upwards [global_average f hf] with t ht htm
  have hft : f t = q t := indicator_of_mem htm q
  rw [hft] at ht
  apply ht.congr'
  filter_upwards [local_agreement a c t htm] with h hh
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  exact indicator_of_mem (hh s hs) q
end Input2ForwardLebesgue525
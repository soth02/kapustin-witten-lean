import KerRealTruncatedKernelMoments934
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open KerRealTruncatedKernelMoments934

namespace KerRealFixedKernelYoung938

theorem representative_fibres (h g : Z → ℝ)
    (heq : h =ᵐ[(volume : Measure Z)] g) (z : Z) :
    (fun q => kernel (z-q) * h q) =ᵐ[(volume : Measure Z)]
      (fun q => kernel (z-q) * g q) := by
  filter_upwards [heq] with q hq using congrArg (fun x => kernel (z-q) * x) hq

theorem representative_integrals (h g : Z → ℝ)
    (heq : h =ᵐ[(volume : Measure Z)] g) (z : Z) :
    (∫ q : Z, kernel (z-q) * h q) = ∫ q : Z, kernel (z-q) * g q :=
  integral_congr_ae (representative_fibres h g heq z)

theorem kernel_neg (t : Z) : kernel (-t) = kernel t := by
  have hr : radius (-t) = radius t := by
    simp [radius, radiusSq]
  simp only [kernel, hr]

theorem young_factor (a b : ℝ≥0∞) :
    (b^2 * a^(4/3 : ℝ))^(1/4 : ℝ) *
      (b^2)^(1/4 : ℝ) * (a^(4/3 : ℝ))^(1/2 : ℝ) = a*b := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  calc
    b^(1/2 : ℝ) * a^(1/3 : ℝ) * b^(1/2 : ℝ) * a^(2/3 : ℝ) =
        (b^(1/2 : ℝ) * b^(1/2 : ℝ)) * (a^(1/3 : ℝ) * a^(2/3 : ℝ)) := by ring
    _ = a*b := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num [mul_comm]

theorem triple_holder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g k : α → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    (∫⁻ q, f q^(1/4 : ℝ) * g q^(1/4 : ℝ) * k q^(1/2 : ℝ) ∂μ) ≤
      (∫⁻ q, f q ∂μ)^(1/4 : ℝ) * (∫⁻ q, g q ∂μ)^(1/4 : ℝ) *
        (∫⁻ q, k q ∂μ)^(1/2 : ℝ) := by
  have h1 := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    ((hf.pow_const (1/2 : ℝ)).mul (hg.pow_const (1/2 : ℝ))).aemeasurable
    hk.aemeasurable (p := (1/2 : ℝ)) (q := (1/2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := ENNReal.lintegral_mul_norm_pow_le (μ := μ) hf.aemeasurable hg.aemeasurable
    (p := (1/2 : ℝ)) (q := (1/2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := mul_le_mul_right' (ENNReal.rpow_le_rpow h2 (by norm_num : (0:ℝ) ≤ 1/2))
    ((∫⁻ q, k q ∂μ)^(1/2 : ℝ))
  have h4 := h1.trans h3
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
    ← ENNReal.rpow_mul, show (1/2:ℝ)*(1/2)=1/4 by norm_num] using h4

theorem kernel_moment_enn (z : Z) :
    (∫⁻ q : Z, (ENNReal.ofReal (kernel (z-q)))^(4/3 : ℝ)) =
      ENNReal.ofReal (∫ t : Z, kernel t^(4/3 : ℝ)) := by
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (kernel_measurable_nonneg.2 _) (by norm_num : (0:ℝ) ≤ 4/3)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((translated_moments _ (Or.inr rfl)).2.2.2 z).1
    (Filter.Eventually.of_forall fun q => Real.rpow_nonneg (kernel_measurable_nonneg.2 _) _),
    ((translated_moments _ (Or.inr rfl)).2.2.2 z).2]

theorem measurable_young_mass (g : Z → ℝ) (hg : Measurable g)
    (hn : ∀ q, 0 ≤ g q)
    (hi : Integrable (fun q : Z => (g q)^2) (volume : Measure Z)) :
    (∫⁻ z : Z, (∫⁻ q : Z, ENNReal.ofReal (kernel (z-q) * g q))^4) ≤
      (ENNReal.ofReal (∫ q : Z, (g q)^2))^2 *
        (ENNReal.ofReal (∫ t : Z, kernel t^(4/3 : ℝ)))^3 := by
  let b : Z → ℝ≥0∞ := fun q => ENNReal.ofReal (g q)
  let a : Z → Z → ℝ≥0∞ := fun z q => ENNReal.ofReal (kernel (z-q))
  let H : ℝ≥0∞ := ENNReal.ofReal (∫ q : Z, (g q)^2)
  let K : ℝ≥0∞ := ENNReal.ofReal (∫ t : Z, kernel t^(4/3 : ℝ))
  let A : Z → ℝ≥0∞ := fun z => ∫⁻ q : Z, b q^2 * a z q^(4/3 : ℝ)
  have hb : Measurable b := hg.ennreal_ofReal
  have ha : Measurable (Function.uncurry a) :=
    (kernel_measurable_nonneg.1.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have haz (z : Z) : Measurable (a z) :=
    (kernel_measurable_nonneg.1.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have hH : (∫⁻ q : Z, b q^2) = H := by
    simp only [b, ← ENNReal.ofReal_pow (hn _)]
    exact (ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun q => sq_nonneg (g q))).symm
  have hK (z : Z) : (∫⁻ q : Z, a z q^(4/3 : ℝ)) = K := kernel_moment_enn z
  have hAm : Measurable A :=
    ((hb.comp measurable_snd).pow_const 2 |>.mul (ha.pow_const (4/3 : ℝ))).lintegral_prod_right'
  have hmass : (∫⁻ z : Z, A z) = H*K := by
    rw [show (∫⁻ z : Z, A z) = ∫⁻ q : Z, ∫⁻ z : Z, b q^2 * a z q^(4/3 : ℝ) from
      lintegral_lintegral_swap
        (((hb.comp measurable_snd).pow_const 2).mul (ha.pow_const (4/3 : ℝ))).aemeasurable]
    have he (q : Z) : (∫⁻ z : Z, a z q^(4/3 : ℝ)) = K := by
      have heq : (fun z => a z q) = a q := by
        funext z
        dsimp [a]
        rw [← kernel_neg (z-q), neg_sub]
      rw [show (fun z => a z q^(4/3 : ℝ)) = (fun z => a q z^(4/3 : ℝ)) by
        funext z
        exact congrArg (fun x : ℝ≥0∞ => x^(4/3 : ℝ)) (congrFun heq z)]
      exact hK q
    have hint (q : Z) : (∫⁻ z : Z, b q^2 * a z q^(4/3 : ℝ)) = b q^2 * K := by
      have hm : Measurable (fun z : Z => a z q^(4/3 : ℝ)) :=
        ((kernel_measurable_nonneg.1.comp (measurable_id.sub measurable_const)).ennreal_ofReal).pow_const _
      rw [lintegral_const_mul _ hm, he q]
    simp_rw [hint]
    rw [lintegral_mul_const _ (hb.pow_const 2), hH]
  have hpoint (z : Z) :
      (∫⁻ q : Z, ENNReal.ofReal (kernel (z-q)*g q))^4 ≤ A z * H * K^2 := by
    have hh0 := triple_holder (volume : Measure Z)
      (fun q => b q^2 * a z q^(4/3 : ℝ)) (fun q => b q^2)
      (fun q => a z q^(4/3 : ℝ))
      ((hb.pow_const 2).mul ((haz z).pow_const (4/3 : ℝ))) (hb.pow_const 2)
      ((haz z).pow_const (4/3 : ℝ))
    have hh : (∫⁻ q : Z, ENNReal.ofReal (kernel (z-q)*g q)) ≤
        (A z)^(1/4 : ℝ) * H^(1/4 : ℝ) * K^(1/2 : ℝ) := by
      calc
        _ = ∫⁻ q : Z, (b q^2*a z q^(4/3 : ℝ))^(1/4 : ℝ) *
            (b q^2)^(1/4 : ℝ) * (a z q^(4/3 : ℝ))^(1/2 : ℝ) := by
          apply lintegral_congr
          intro q
          rw [young_factor]
          exact ENNReal.ofReal_mul (kernel_measurable_nonneg.2 _)
        _ ≤ _ := by simpa only [hH, hK z] using hh0
    have hh4 := ENNReal.rpow_le_rpow hh (by norm_num : (0:ℝ) ≤ 4)
    have hp : ((A z)^(1/4 : ℝ) * H^(1/4 : ℝ) * K^(1/2 : ℝ))^(4 : ℝ) =
        A z * H * K^2 := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num
    rw [hp] at hh4
    simpa only [ENNReal.rpow_ofNat] using hh4
  calc
    _ ≤ ∫⁻ z : Z, A z * H * K^2 := lintegral_mono hpoint
    _ = H^2*K^3 := by
      rw [lintegral_mul_const _ (hAm.mul_const H), lintegral_mul_const _ hAm, hmass]
      ring

theorem measurable_young (g : Z → ℝ) (hg : Measurable g)
    (hn : ∀ q, 0 ≤ g q)
    (hi : Integrable (fun q : Z => (g q)^2) (volume : Measure Z)) :
    (∀ᵐ z : Z ∂(volume : Measure Z),
      Integrable (fun q : Z => kernel (z-q) * g q) (volume : Measure Z)) ∧
    AEStronglyMeasurable (fun z : Z => ∫ q : Z, kernel (z-q) * g q)
      (volume : Measure Z) ∧
    Integrable (fun z : Z => |∫ q : Z, kernel (z-q) * g q|^4)
      (volume : Measure Z) ∧
    (∫ z : Z, |∫ q : Z, kernel (z-q) * g q|^4) ^ (1/4 : ℝ) ≤
      (∫ t : Z, kernel t ^ (4/3 : ℝ)) ^ (3/4 : ℝ) *
        Real.sqrt (∫ q : Z, (g q)^2) := by
  let U : Z → ℝ≥0∞ := fun z => ∫⁻ q : Z, ENNReal.ofReal (kernel (z-q)*g q)
  let S : Z → ℝ := fun z => ∫ q : Z, kernel (z-q)*g q
  let H : ℝ := ∫ q : Z, (g q)^2
  let K : ℝ := ∫ t : Z, kernel t^(4/3 : ℝ)
  have hH : 0 ≤ H := integral_nonneg fun q => sq_nonneg (g q)
  have hK : 0 ≤ K := (translated_moments _ (Or.inr rfl)).2.1
  have hU : Measurable U :=
    (((kernel_measurable_nonneg.1.comp (measurable_fst.sub measurable_snd)).mul
      (hg.comp measurable_snd)).ennreal_ofReal).lintegral_prod_right'
  have hS (z : Z) : S z = (U z).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun q => mul_nonneg (kernel_measurable_nonneg.2 _) (hn q))
      ((kernel_measurable_nonneg.1.comp (measurable_const.sub measurable_id)).mul hg).aestronglyMeasurable
  have hSm : Measurable S := by
    have he : S = fun z => (U z).toReal := funext hS
    rw [he]
    exact hU.ennreal_toReal
  have hmass : (∫⁻ z : Z, (U z)^4) ≤ (ENNReal.ofReal H)^2*(ENNReal.ofReal K)^3 :=
    measurable_young_mass g hg hn hi
  have hR : (ENNReal.ofReal H)^2*(ENNReal.ofReal K)^3 < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hgood : ∀ᵐ z : Z ∂(volume : Measure Z), U z < ⊤ := by
    filter_upwards [ae_lt_top (hU.pow_const 4) (hmass.trans_lt hR).ne] with z hz
    exact (ENNReal.pow_lt_top_iff.mp hz).resolve_right (by norm_num)
  have hfib : ∀ᵐ z : Z ∂(volume : Measure Z),
      Integrable (fun q : Z => kernel (z-q)*g q) (volume : Measure Z) := by
    filter_upwards [hgood] with z hz
    refine ⟨((kernel_measurable_nonneg.1.comp (measurable_const.sub measurable_id)).mul hg).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun q => mul_nonneg (kernel_measurable_nonneg.2 _) (hn q))]
    exact hz
  have hb : (∫⁻ z : Z, ENNReal.ofReal (|S z|^4)) ≤
      (ENNReal.ofReal H)^2*(ENNReal.ofReal K)^3 := by
    apply le_trans (lintegral_mono fun z => ?_) hmass
    rw [hS, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact pow_le_pow_left' ENNReal.ofReal_toReal_le 4
  have hi4 : Integrable (fun z : Z => |S z|^4) (volume : Measure Z) := by
    refine ⟨?_, ?_⟩
    · simpa only [Real.norm_eq_abs] using (hSm.norm.pow_const 4).aestronglyMeasurable
    ·
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => pow_nonneg (abs_nonneg _) _)]
      exact hb.trans_lt hR
  have hreal : (∫ z : Z, |S z|^4) ≤ H^2*K^3 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi4
      (Filter.Eventually.of_forall fun z => pow_nonneg (abs_nonneg _) _)] at hb
    have ht := ENNReal.toReal_mono hR.ne hb
    have hn4 : 0 ≤ ∫ z : Z, |S z|^4 := integral_nonneg fun z => pow_nonneg (abs_nonneg _) _
    simpa only [ENNReal.toReal_ofReal hn4,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hH,
      ENNReal.toReal_ofReal hK] using ht
  refine ⟨hfib, hSm.aestronglyMeasurable, hi4, ?_⟩
  calc
    _ ≤ (H^2*K^3)^(1/4 : ℝ) := Real.rpow_le_rpow
      (integral_nonneg fun z => pow_nonneg (abs_nonneg _) _) hreal (by norm_num)
    _ = K^(3/4 : ℝ) * Real.sqrt H := by
      rw [Real.mul_rpow (sq_nonneg H) (pow_nonneg hK _),
        ← Real.rpow_natCast H 2, ← Real.rpow_natCast K 3,
        ← Real.rpow_mul hH, ← Real.rpow_mul hK, Real.sqrt_eq_rpow]
      norm_num [mul_comm]

theorem fixed_kernel_young
    (h : Z → ℝ)
    (hmeas : AEStronglyMeasurable h (volume : Measure Z))
    (hnonneg : ∀ q : Z, 0 ≤ h q)
    (htwo : Integrable (fun q : Z => (h q)^2) (volume : Measure Z)) :
    (∀ᵐ z : Z ∂(volume : Measure Z),
      Integrable (fun q : Z => kernel (z-q) * h q) (volume : Measure Z)) ∧
    AEStronglyMeasurable (fun z : Z => ∫ q : Z, kernel (z-q) * h q)
      (volume : Measure Z) ∧
    Integrable (fun z : Z => |∫ q : Z, kernel (z-q) * h q|^4)
      (volume : Measure Z) ∧
    (∫ z : Z, |∫ q : Z, kernel (z-q) * h q|^4) ^ (1/4 : ℝ) ≤
      (∫ t : Z, kernel t ^ (4/3 : ℝ)) ^ (3/4 : ℝ) *
        Real.sqrt (∫ q : Z, (h q)^2) ∧
    (∫ t : Z, kernel t ^ (4/3 : ℝ)) ^ (3/4 : ℝ) *
        Real.sqrt (∫ q : Z, (h q)^2) ≤
      fixedD * Real.sqrt (∫ q : Z, (h q)^2) := by
  let g : Z → ℝ := fun q => max (hmeas.mk h q) 0
  have hg : Measurable g := hmeas.measurable_mk.max measurable_const
  have hn : ∀ q, 0 ≤ g q := fun q => le_max_right _ _
  have heq : h =ᵐ[(volume : Measure Z)] g := by
    filter_upwards [hmeas.ae_eq_mk] with q hq
    dsimp [g]
    rw [← hq, max_eq_left (hnonneg q)]
  have heq2 : (fun q => (h q)^2) =ᵐ[(volume : Measure Z)] (fun q => (g q)^2) :=
    heq.fun_comp (fun x => x^2)
  have hgi := htwo.congr heq2
  have hh := measurable_young g hg hn hgi
  have heS : (fun z : Z => ∫ q : Z, kernel (z-q)*h q) =
      (fun z : Z => ∫ q : Z, kernel (z-q)*g q) :=
    funext (representative_integrals h g heq)
  have heH := integral_congr_ae heq2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hh.1] with z hz
    exact hz.congr (representative_fibres h g heq z).symm
  · rw [heS]
    exact hh.2.1
  · simpa only [representative_integrals h g heq] using hh.2.2.1
  · simpa only [representative_integrals h g heq, heH] using hh.2.2.2
  · apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hb := fixedD_pos_and_bound.2 (0 : Z)
    rw [((translated_moments _ (Or.inr rfl)).2.2.2 (0 : Z)).2] at hb
    exact hb

end KerRealFixedKernelYoung938

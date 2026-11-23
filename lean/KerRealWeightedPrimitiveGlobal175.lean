import KerRealWeightedPrimitiveEstimates1154
import KerRealProjectedHardy916
import KerRealLiteralReconstruction1106
import KerRealStrandDistanceWeightRatio1140

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealWeightedPrimitiveGlobal175
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation KWMinimumTarget
open MeasureTheory Set
open KerRealWeightedPrimitiveEstimates1154
open scoped ContDiff ENNReal

noncomputable def hardyInput1154 (f : Field) (z : SpatialPoint) : ℝ≥0∞ :=
  by
    classical
    exact if z ∈ spatialH then ENNReal.ofReal (‖proj 3 f z‖^2 / (z 2)^2) else 0

theorem hardyInput_measurable1154 (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    Measurable (hardyInput1154 f) := by
  classical
  have hc : ContinuousOn (fun z => ‖proj 3 f z‖^2 / (z 2)^2) spatialH := by
    simpa only [KerRealProjectedHardy916.coeff_norm_sq916] using
      KerRealProjectedHardy916.hardy_continuousOn916 f hf
  exact (ENNReal.continuous_ofReal.comp_continuousOn hc).measurable_piecewise
    (g := fun _ : SpatialPoint => (0 : ℝ≥0∞)) continuousOn_const (isOpen_lt continuous_const (continuous_apply 2)).measurableSet

theorem hardyInput_finite1154 (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure) :
    (∫⁻ z, hardyInput1154 f z ∂spatialMeasure) < (⊤ : ℝ≥0∞) := by
  have hG := (field_hardy1154 f hf hE).hasFiniteIntegral
  have hfin := (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (fun z => div_nonneg (sq_nonneg _) (sq_nonneg _)))).mp hG
  apply lt_of_le_of_lt (lintegral_mono (fun z => ?_)) hfin
  unfold hardyInput1154
  split_ifs <;> simp

/-- A nonsharp global averaging bound; its input is the genuine global Hardy density. -/
theorem averaging_bound1154 (g : SpatialPoint → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, (∫⁻ t in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (t^4) * g (dilate1154 t z)) ∂spatialMeasure) ≤
      ∫⁻ z, g z ∂spatialMeasure := by
  have hm : Measurable (fun p : SpatialPoint × ℝ => dilate1154 p.2 p.1) := by
    apply Continuous.measurable
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun p : SpatialPoint × ℝ => p.1 0)
      exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : SpatialPoint × ℝ => p.1 1)
      exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : SpatialPoint × ℝ => p.2 * p.1 2)
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
  rw [lintegral_lintegral_swap ((measurable_snd.pow_const 4).ennreal_ofReal.mul (hg.comp hm)).aemeasurable]
  calc
    (∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z,
        ENNReal.ofReal (t^4) * g (dilate1154 t z) ∂spatialMeasure)
      = ∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (t^4) * (ENNReal.ofReal t⁻¹ * ∫⁻ z, g z ∂spatialMeasure) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_dilate1154 g hg t ht.1]
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z, g z ∂spatialMeasure := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        apply mul_le_of_le_one_left'
        apply ENNReal.ofReal_le_one.mpr
        have hpow : t^3 ≤ 1 := pow_le_one₀ ht.1.le ht.2
        have heq : t^4 * t⁻¹ = t^3 := by field_simp [ne_of_gt ht.1]; ring
        simpa only [heq] using hpow
    _ = _ := by simp

/-- Valid for arbitrary integrands, including nonintegrable ones; no finiteness is inferred. -/
theorem enorm_integral_unit_sq1154 (h : ℝ → PairValue) :
    ‖∫ t in Ioc (0 : ℝ) 1, h t‖ₑ^2 ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ‖h t‖ₑ^2 := by
  by_cases hm : AEStronglyMeasurable h (volume.restrict (Ioc (0 : ℝ) 1))
  · have hcs := lintegral_mul_sq1154 (u := fun _ : ℝ => (1 : ℝ≥0∞))
      (v := fun t => ‖h t‖ₑ) aemeasurable_const hm.enorm
    have hnorm := pow_le_pow_left' (enorm_integral_le_lintegral_enorm
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) h) 2
    apply hnorm.trans
    simpa using hcs
  · rw [integral_non_aestronglyMeasurable hm]
    simp

noncomputable def normalizedIntegrand1154 (d : Data) (f : Field)
    (z : SpatialPoint) (t : ℝ) : PairValue :=
  ((weight d z * z 2)⁻¹ * weight d (dilate1154 t z)) •
    pair (co 3 2 f (dilate1154 t z)) (-co 3 3 f (dilate1154 t z))

theorem normalized_integral1154 (d : Data) (f : Field) (z : SpatialPoint)
    (hz : z ∈ spatialH) :
    (∫ t in Ioc (0 : ℝ) 1, normalizedIntegrand1154 d f z t) =
      ((z 2)^2)⁻¹ • ((weight d z)⁻¹ • psi d f z) := by
  have hy : z 2 ≠ 0 := ne_of_gt (show 0 < z 2 from hz)
  have hw : weight d z ≠ 0 := ne_of_gt (KerRealOddFourCurrent902.weight_pos d z)
  let raw : ℝ → PairValue := fun t => weight d (dilate1154 t z) •
    pair (co 3 2 f (dilate1154 t z)) (-co 3 3 f (dilate1154 t z))
  have hx : (∫ t in Ioc (0 : ℝ) 1, raw t) = (z 2)⁻¹ • psi d f z := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hchange := intervalIntegral.integral_comp_mul_left
      (fun s => weight d (liftHeight z s) •
        pair (co 3 2 f (liftHeight z s)) (-co 3 3 f (liftHeight z s)))
      (a := (0 : ℝ)) (b := 1) hy
    simpa only [raw, dilate1154, KWJoinObjects796.psi, zero_mul, one_mul, mul_comm (z 2)] using hchange
  calc
    (∫ t in Ioc (0 : ℝ) 1, normalizedIntegrand1154 d f z t)
      = ∫ t in Ioc (0 : ℝ) 1, (weight d z * z 2)⁻¹ • raw t := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => mul_smul _ _ _)
    _ = (weight d z * z 2)⁻¹ • (∫ t in Ioc (0 : ℝ) 1, raw t) := integral_smul _ _
    _ = ((z 2)^2)⁻¹ • ((weight d z)⁻¹ • psi d f z) := by
        rw [hx, smul_smul, smul_smul]
        congr 1
        field_simp
        <;> ring


theorem normalized_norm_bound1154 (d : Data) (f : Field) (M : ℝ)
    (hR : ∀ z ∈ spatialH, ∀ s : ℝ, 0 < s → s ≤ z 2 →
      weight d (liftHeight z s) / weight d z ≤ Real.exp (2*M) * (s / z 2))
    (z : SpatialPoint) (hz : z ∈ spatialH) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖normalizedIntegrand1154 d f z t‖^2 ≤
      Real.exp (2*M)^2 * t^4 *
        (‖proj 3 f (dilate1154 t z)‖^2 / ((dilate1154 t z) 2)^2) := by
  have hy : 0 < z 2 := hz
  have ht0 : 0 < t := ht.1
  have hty : 0 < t * z 2 := mul_pos ht.1 hy
  have htle : t * z 2 ≤ z 2 := by nlinarith [ht.2]
  have hr := hR z hz (t * z 2) hty htle
  have he : (t * z 2) / z 2 = t := by field_simp
  rw [he] at hr
  have hw := KerRealOddFourCurrent902.weight_pos d z
  have hwt := KerRealOddFourCurrent902.weight_pos d (dilate1154 t z)
  have ha : 0 ≤ (weight d z * z 2)⁻¹ * weight d (dilate1154 t z) := by positivity
  have hb : (weight d z * z 2)⁻¹ * weight d (dilate1154 t z) ≤
      Real.exp (2*M) * t / z 2 := by
    convert div_le_div_of_nonneg_right hr hy.le using 1 <;>
      simp only [dilate1154] <;> field_simp [ne_of_gt hw, ne_of_gt hy] <;> ring
  have hn : ‖normalizedIntegrand1154 d f z t‖ ≤
      (Real.exp (2*M) * t / z 2) * ‖proj 3 f (dilate1154 t z)‖ := by
    rw [normalizedIntegrand1154, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_mul hb (pair_le_proj1154 f _) (norm_nonneg _) (by positivity)
  have ha' : 0 ≤ (Real.exp (2*M) * t / z 2) * ‖proj 3 f (dilate1154 t z)‖ := by positivity
  have hsq : ‖normalizedIntegrand1154 d f z t‖^2 ≤
      ((Real.exp (2*M) * t / z 2) * ‖proj 3 f (dilate1154 t z)‖)^2 := by
    exact (sq_le_sq₀ (norm_nonneg _) ha').mpr hn
  apply hsq.trans_eq
  change _ = Real.exp (2*M)^2 * t^4 *
    (‖proj 3 f (dilate1154 t z)‖^2 / (t * z 2)^2)
  field_simp [ne_of_gt ht.1, ne_of_gt hy]
  <;> ring

theorem normalized_enorm_bound1154 (d : Data) (f : Field) (M : ℝ)
    (hR : ∀ z ∈ spatialH, ∀ s : ℝ, 0 < s → s ≤ z 2 →
      weight d (liftHeight z s) / weight d z ≤ Real.exp (2*M) * (s / z 2))
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    ENNReal.ofReal (‖(weight d z)⁻¹ • psi d f z‖^2 / (z 2)^4) ≤
      ENNReal.ofReal (Real.exp (2*M)^2) *
        ∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (t^4) * hardyInput1154 f (dilate1154 t z) := by
  have hcs := enorm_integral_unit_sq1154 (normalizedIntegrand1154 d f z)
  rw [normalized_integral1154 d f z hz] at hcs
  have hnv (v : PairValue) (y : ℝ) : ‖(y^2)⁻¹ • v‖^2 = ‖v‖^2 / y^4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg y)), mul_pow]
    rw [← inv_pow, ← pow_mul]
    ring
  have hnorm : ENNReal.ofReal (‖(weight d z)⁻¹ • psi d f z‖^2 / (z 2)^4) =
      ‖((z 2)^2)⁻¹ • ((weight d z)⁻¹ • psi d f z)‖ₑ^2 := by
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), hnv]
  rw [hnorm]
  apply hcs.trans
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hmem : dilate1154 t z ∈ spatialH := (dilate_mem1154 t ht.1 z).mpr hz
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
    hardyInput1154, if_pos hmem, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (normalized_norm_bound1154 d f M hR z hz t ht)

end KerRealWeightedPrimitiveGlobal175

set_option autoImplicit false
noncomputable section
namespace KerRealWeightedPrimitiveGlobal175
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation KWMinimumTarget
open KerRealProjectedHardy916 KerRealOddFourCurrent902
open KerRealLiteralReconstruction1106 KerRealStrandDistanceWeightRatio1140
open MeasureTheory
open scoped ContDiff ENNReal

theorem weighted_primitive_fourth_power_integrable175
    (hb : BottomTrace) (hp : PrimitiveFubini) (hz : ZeroVerticalConstant)
    (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) :
    Integrable
      (fun z : SpatialPoint => ‖(weight d z)⁻¹ • psi d f z‖^2 / (z 2)^4)
      spatialMeasure := by
  obtain ⟨M, hM, hbound⟩ := strand_distance_and_weight_ratio1140 d hs.2.2.1
  have hR : ∀ z ∈ spatialH, ∀ s : ℝ, 0 < s → s ≤ z 2 →
      weight d (liftHeight z s) / weight d z ≤ Real.exp (2*M) * (s / z 2) := by
    intro z hz s hs0 hsy
    exact (hbound z hz s hs0 hsy).2.2.2
  have hpsi := (odd4_reconstruct796 hb hp hz d hd hs f hf hE hker).1
  have hw := KerRealDefectVerticalConstancy1014.weight_contDiffOn1014 d hs
  have hQ : ContinuousOn (fun z => (weight d z)⁻¹ • psi d f z) spatialH :=
    ((hw.inv (fun z _ => ne_of_gt (KerRealOddFourCurrent902.weight_pos d z))).smul hpsi).continuousOn
  have hc : ContinuousOn
      (fun z : SpatialPoint => ‖(weight d z)⁻¹ • psi d f z‖^2 / (z 2)^4) spatialH := by
    apply (hQ.norm.pow 2).div ((continuous_apply 2).continuousOn.pow 4)
    intro z hz
    exact pow_ne_zero 4 (ne_of_gt hz)
  refine ⟨hc.aestronglyMeasurable
    (isOpen_lt continuous_const (continuous_apply 2)).measurableSet, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (fun z => div_nonneg (sq_nonneg _) (by positivity)))).mpr
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (2*M)^2)
  calc
    (∫⁻ z, ENNReal.ofReal (‖(weight d z)⁻¹ • psi d f z‖^2 / (z 2)^4) ∂spatialMeasure)
      ≤ ∫⁻ z, K * (∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (t^4) *
            KerRealWeightedPrimitiveGlobal175.hardyInput1154 f
              (KerRealWeightedPrimitiveEstimates1154.dilate1154 t z)) ∂spatialMeasure := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem
          (isOpen_lt continuous_const (continuous_apply 2)).measurableSet] with z hz0
        exact KerRealWeightedPrimitiveGlobal175.normalized_enorm_bound1154 d f M hR z hz0
    _ = K * ∫⁻ z, (∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (t^4) *
            KerRealWeightedPrimitiveGlobal175.hardyInput1154 f
              (KerRealWeightedPrimitiveEstimates1154.dilate1154 t z)) ∂spatialMeasure := by
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ K * ∫⁻ z, KerRealWeightedPrimitiveGlobal175.hardyInput1154 f z ∂spatialMeasure :=
        mul_le_mul_left' (KerRealWeightedPrimitiveGlobal175.averaging_bound1154 _
          (KerRealWeightedPrimitiveGlobal175.hardyInput_measurable1154 f hf)) K
    _ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (KerRealWeightedPrimitiveGlobal175.hardyInput_finite1154 f hf hE)

end KerRealWeightedPrimitiveGlobal175

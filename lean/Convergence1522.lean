import Translation525
import Contract525
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Input2SteklovConvergence1522
open Input2SteklovContraction525

theorem average_sub_identity {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] [CompleteSpace K] (g : ℝ → K) (R h : ℝ)
    (hh : h ≠ 0) (hg : IntervalIntegrable g volume R (R+h)) :
    h⁻¹ • (∫ t in R..R+h, g t) - g R =
      h⁻¹ • (∫ t in R..R+h, g t - g R) := by
  rw [intervalIntegral.integral_sub hg intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp [smul_sub, smul_smul, hh]

theorem error_square_bound {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] [CompleteSpace K]
    (g : ℝ → K) (hg : MemLp g 2 volume) (hgm : StronglyMeasurable g)
    (a c h : ℝ) (hh : 0 < h) :
    eLpNorm (fun R : ℝ => h⁻¹ • (∫ t in R..R+h, g t) - g R) 2
        (volume.restrict (Ioo a c)) ^ (2 : ℕ) ≤
      ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h,
        eLpNorm (fun R : ℝ => g (R+s) - g R) 2
          (volume.restrict (Ioo a c)) ^ (2 : ℕ) := by
  have HB (R : ℝ) :
      ENNReal.ofReal (‖h⁻¹ • (∫ t in R..R+h, g t) - g R‖^2) ≤
        ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h,
          ENNReal.ofReal (‖g (R+s) - g R‖^2) := by
    have hm : MemLp g 2 (volume.restrict (Ioc R (R+h))) :=
      hg.mono_measure Measure.restrict_le_self
    have hd : MemLp (fun t => g t - g R) 2 (volume.restrict (Ioc R (R+h))) :=
      hm.sub (memLp_const _)
    have hi : IntervalIntegrable g volume R (R+h) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : R ≤ R+h)]
      exact hm.integrable (by norm_num)
    rw [average_sub_identity g R h hh.ne' hi]
    have H := ENNReal.ofReal_le_ofReal (interval_jensen R h hh (fun t => g t - g R) hd)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hh.le)] at H
    have he : (∫ t in R..R+h, ‖g t - g R‖^2) =
        ∫ s in (0:ℝ)..h, ‖g (R+s) - g R‖^2 := by
      simpa [add_comm] using (intervalIntegral.integral_comp_add_right
        (fun t => ‖g t - g R‖^2) R (a := (0:ℝ)) (b := h)).symm
    have hs : Integrable (fun s => ‖g (R+s) - g R‖^2)
        (volume.restrict (Ioc 0 h)) := by
      exact (((hg.comp_measurePreserving (measurePreserving_add_left volume R)).mono_measure
        Measure.restrict_le_self).sub (memLp_const _)).norm.integrable_sq
    rw [he, intervalIntegral.integral_of_le hh.le,
      ofReal_integral_eq_lintegral_ofReal hs
        (Eventually.of_forall (fun s => sq_nonneg _))] at H
    exact H
  rw [square_eLpNorm]
  calc
    _ ≤ ∫⁻ R in Ioo a c, ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h,
        ENNReal.ofReal (‖g (R+s) - g R‖^2) := lintegral_mono HB
    _ = ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h, ∫⁻ R in Ioo a c,
        ENNReal.ofReal (‖g (R+s) - g R‖^2) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lintegral_swap]
      exact (((hgm.comp_measurable (measurable_fst.add measurable_snd)).sub
        (hgm.comp_measurable measurable_fst)).norm.measurable.pow_const 2).ennreal_ofReal.aemeasurable
    _ = _ := by simp only [square_eLpNorm]

theorem global_strong_tendsto {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (g : ℝ → K) (hg : MemLp g 2 volume) (hgm : StronglyMeasurable g)
    (a c : ℝ) (hac : a < c) :
    Tendsto (fun h : ℝ => eLpNorm
      (fun R : ℝ => h⁻¹ • (∫ t in R..R+h, g t) - g R) 2
      (volume.restrict (Ioo a c))) (𝓝[>] 0) (𝓝 0) := by
  have HT := Input2SteklovTranslation525.translation_tendsto a c 1 hac (by norm_num)
    g (hg.mono_measure Measure.restrict_le_self)
  have HT2 := (ENNReal.continuous_rpow_const (y := (2:ℝ))).continuousAt.tendsto.comp HT
  simp only [Function.comp_def, ENNReal.rpow_two, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at HT2
  have HS : Tendsto (fun h : ℝ => eLpNorm
      (fun R : ℝ => h⁻¹ • (∫ t in R..R+h, g t) - g R) 2
      (volume.restrict (Ioo a c)) ^ (2 : ℕ)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      exact (not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ b) hb).elim
    · intro b hb
      obtain ⟨d, hd, hdb⟩ := exists_between hb
      have HE := (tendsto_order.mp HT2).2 d hd
      obtain ⟨δ, hδ, Hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp HE
      filter_upwards [Ioc_mem_nhdsGT hδ] with h hh
      have H := error_square_bound g hg hgm a c h hh.1
      have HI : (∫⁻ s in Ioc 0 h, eLpNorm (fun R : ℝ => g (R+s) - g R) 2
          (volume.restrict (Ioo a c)) ^ (2 : ℕ)) ≤ ENNReal.ofReal h * d := by
        calc
          _ ≤ ∫⁻ _s in Ioc 0 h, d := by
            apply setLIntegral_mono' measurableSet_Ioc
            intro s hs
            exact (Hδ ⟨hs.1, hs.2.trans hh.2⟩).le
          _ = _ := by simp [Real.volume_Ioc, mul_comm]
      have HC : ENNReal.ofReal h⁻¹ * ENNReal.ofReal h = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hh.1.le),
          inv_mul_cancel₀ hh.1.ne', ENNReal.ofReal_one]
      have HH := H.trans (mul_le_mul_left' HI (ENNReal.ofReal h⁻¹))
      rw [← mul_assoc, HC, one_mul] at HH
      exact HH.trans_lt hdb
  have H := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).continuousAt.tendsto.comp HS
  simpa only [Function.comp_def, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2:ℝ)*(1/2)=1 by norm_num,
    ENNReal.rpow_one, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] using H

theorem global_tendsto {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (g : ℝ → K) (hg : MemLp g 2 volume) (a c : ℝ) (hac : a < c) :
    Tendsto (fun h : ℝ => eLpNorm
      (fun R : ℝ => h⁻¹ • (∫ t in R..R+h, g t) - g R) 2
      (volume.restrict (Ioo a c))) (𝓝[>] 0) (𝓝 0) := by
  let G := hg.1.mk g
  have he : g =ᵐ[volume] G := hg.1.ae_eq_mk
  have hG : MemLp G 2 volume := hg.ae_eq he
  have H := global_strong_tendsto G hG hg.1.stronglyMeasurable_mk a c hac
  have havg (h R : ℝ) : (∫ t in R..R+h, g t) = ∫ t in R..R+h, G t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [he] with t ht using fun _ => ht
  have hn (h : ℝ) : eLpNorm
      (fun R : ℝ => h⁻¹ • (∫ t in R..R+h, g t) - g R) 2
      (volume.restrict (Ioo a c)) = eLpNorm
      (fun R : ℝ => h⁻¹ • (∫ t in R..R+h, G t) - G R) 2
      (volume.restrict (Ioo a c)) := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_of_ae he] with R hR
    rw [havg, hR]
  simpa only [hn] using H

theorem steklov_tendsto {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (a c h0 : ℝ) (hac : a < c) (hh0 : 0 < h0)
    (g : ℝ → K) (hg : MemLp g 2 (volume.restrict (Ioo a (c + h0)))) :
    Tendsto (fun h : ℝ => eLpNorm
      (fun R : ℝ => h⁻¹ • (∫ t in R..R+h, g t) - g R) 2
      (volume.restrict (Ioo a c))) (𝓝[>] 0) (𝓝 0) := by
  let G : ℝ → K := (Ioo a (c+h0)).indicator g
  have hG : MemLp G 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioo).2 hg
  have H := global_tendsto G hG a c hac
  apply H.congr'
  have HB : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ h0 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hh0).filter_mono
      nhdsWithin_le_nhds] with h hp hs using ⟨hp, hs.le⟩
  filter_upwards [HB] with h hh
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with R hR
  have hbase : G R = g R := indicator_of_mem (by constructor <;> linarith [hR.1, hR.2]) g
  rw [hbase]
  congr 1
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith : R ≤ R+h)] at ht
  exact indicator_of_mem (by constructor <;> linarith [hR.1, hR.2, ht.1, ht.2]) g

end Input2SteklovConvergence1522

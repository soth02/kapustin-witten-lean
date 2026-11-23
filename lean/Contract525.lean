import Norm525
import LocalJensen525
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
namespace Input2SteklovContraction525

theorem global_window_contraction_ae {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] [CompleteSpace K]
    (g : ℝ → K) (hg : MemLp g 2 volume)
    (a c h : ℝ) (hh : 0 < h) :
    eLpNorm (fun R : ℝ => h⁻¹ • ∫ t in R..R+h, g t) 2
      (volume.restrict (Ioo a c)) ≤ eLpNorm g 2 volume := by
  let G := hg.1.mk g
  have he : g =ᵐ[volume] G := hg.1.ae_eq_mk
  have hG : MemLp G 2 volume := hg.ae_eq he
  have H := global_window_contraction G hG hg.1.stronglyMeasurable_mk a c h hh
  have havg : (fun R : ℝ => h⁻¹ • ∫ t in R..R+h, g t) =
      (fun R : ℝ => h⁻¹ • ∫ t in R..R+h, G t) := by
    funext R
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [he] with t ht using fun _ => ht
  rw [havg, eLpNorm_congr_ae he]
  exact H

theorem steklov_memLp_and_contraction {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (a c h0 h : ℝ) (hac : a < c) (hh : 0 < h) (hhh0 : h ≤ h0)
    (g : ℝ → K) (hg : MemLp g 2 (volume.restrict (Set.Ioo a (c + h0)))) :
    MemLp (fun R : ℝ => h⁻¹ • ∫ t in R..R + h, g t) 2 (volume.restrict (Set.Ioo a c)) ∧
    eLpNorm (fun R : ℝ => h⁻¹ • ∫ t in R..R + h, g t) 2 (volume.restrict (Set.Ioo a c)) ≤
      eLpNorm g 2 (volume.restrict (Set.Ioo a (c + h0))) := by
  let G : ℝ → K := (Ioo a (c+h0)).indicator g
  have hG : MemLp G 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioo).2 hg
  have he (R : ℝ) (hR : R ∈ Ioo a c) :
      (h⁻¹ • ∫ t in R..R+h, G t) = h⁻¹ • ∫ t in R..R+h, g t := by
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : R ≤ R+h)] at ht
    exact indicator_of_mem (by constructor <;> linarith [hR.1, hR.2, ht.1, ht.2]) g
  have hae : (fun R : ℝ => h⁻¹ • ∫ t in R..R+h, G t) =ᵐ[volume.restrict (Ioo a c)]
      (fun R : ℝ => h⁻¹ • ∫ t in R..R+h, g t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with R hR using he R hR
  have hGI : Integrable G volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 (hg.integrable (by norm_num))
  have HC := hGI.continuous_primitive (0:ℝ)
  have HP : Continuous (fun R : ℝ => h⁻¹ • ∫ t in R..R+h, G t) := by
    have heq : (fun R : ℝ => h⁻¹ • ∫ t in R..R+h, G t) =
        (fun R : ℝ => h⁻¹ • ((∫ t in (0:ℝ)..R+h, G t) - (∫ t in (0:ℝ)..R, G t))) := by
      funext R
      rw [intervalIntegral.integral_interval_sub_left hGI.intervalIntegrable hGI.intervalIntegrable]
    rw [heq]
    exact ((HC.comp (continuous_id.add continuous_const)).sub HC).const_smul _
  have HM : MemLp (fun R : ℝ => h⁻¹ • ∫ t in R..R+h, G t) 2
      (volume.restrict (Ioo a c)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn HP.continuousOn
    apply MemLp.of_bound HP.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with R hR
    exact hC R ⟨hR.1.le, hR.2.le⟩
  constructor
  · exact HM.ae_eq hae
  · have H := global_window_contraction_ae G hG a c h hh
    rw [eLpNorm_congr_ae hae] at H
    simpa only [G, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo] using H

end Input2SteklovContraction525

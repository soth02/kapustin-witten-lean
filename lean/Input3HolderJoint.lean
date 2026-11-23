import Input3HolderSquared
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
open MeasureTheory Set Filter Input3HolderRadial Input3HolderSlice
namespace Input3HolderJoint

noncomputable def band (a b : ℝ) := volume.restrict (Icc a b)
noncomputable def weighted (s : ℝ) (f : ℝ → Space → ℝ) (z : ℝ × Space) :=
  (‖z.2‖+|z.1-s|)^(1/3:ℝ) * f z.1 z.2

theorem height_integrable {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) :
    Integrable (fun y => |y-s|^(-(2/3):ℝ)) (band a b) := by
  have hp (u v : ℝ) := intervalIntegral.intervalIntegrable_rpow' (a := u) (b := v)
    (by norm_num : (-1:ℝ) < -(2/3))
  have hleft : IntervalIntegrable (fun y => (s-y)^(-(2/3):ℝ)) volume a s := by
    simpa using (hp (s-a) 0).comp_sub_left s
  have hright : IntervalIntegrable (fun y => (y-s)^(-(2/3):ℝ)) volume s b := by
    simpa using (hp 0 (b-s)).comp_sub_right s
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (has.trans hsb)).mp
  apply IntervalIntegrable.trans (b := s)
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le has).mpr
    apply ((intervalIntegrable_iff_integrableOn_Icc_of_le has).mp hleft).congr_fun _ measurableSet_Icc
    intro y hy
    simp only [abs_of_nonpos (sub_nonpos.mpr hy.2),neg_sub]
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hsb).mpr
    apply ((intervalIntegrable_iff_integrableOn_Icc_of_le hsb).mp hright).congr_fun _ measurableSet_Icc
    intro y hy; simp only [abs_of_nonneg (sub_nonneg.mpr hy.1)]

/-- Joint absolute integrability on the original three-dimensional cube
through the source height. The two L² estimates are needed only off that height. -/
theorem joint {a s b C D : ℝ} (has : a ≤ s) (hsb : s ≤ b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (f : ℝ → Space → ℝ) (hf0 : ∀ y x, 0 ≤ f y x)
    (hmeas : AEStronglyMeasurable (Function.uncurry f) ((band a b).prod cube))
    (hrow : ∀ y ∈ Icc a b, y ≠ s →
      MemLp (f y) 2 cube ∧ MemLp (moment (f y)) 2 cube ∧
      (∫ x, f y x ^ 2 ∂cube) ≤ C * (|y-s|⁻¹)^5 ∧
      (∫ x, moment (f y) x ^ 2 ∂cube) ≤ D * |y-s|⁻¹) :
    Integrable (weighted s f) ((band a b).prod cube) := by
  haveI : SFinite cube := by unfold cube; infer_instance
  have hm : AEStronglyMeasurable (weighted s f) ((band a b).prod cube) :=
    (((continuous_norm.comp continuous_snd).add ((continuous_fst.sub continuous_const).abs)).measurable.pow_const
      (1/3:ℝ)).aestronglyMeasurable.mul hmeas
  have hnon (z : ℝ × Space) : 0 ≤ weighted s f z :=
    mul_nonneg (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _)) _) (hf0 _ _)
  have hae : ∀ᵐ y ∂band a b, y ∈ Icc a b ∧ y ≠ s :=
    (ae_restrict_mem (μ := volume) measurableSet_Icc).and
      (ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y : ℝ ∂volume, y ≠ s))
  have hs : ∀ᵐ y ∂band a b, Integrable (fun x => weighted s f (y,x)) cube ∧
      (∫ x, weighted s f (y,x) ∂cube) ≤
        (factor * (Real.sqrt C + Real.sqrt D)) * |y-s|^(-(2/3):ℝ) := by
    filter_upwards [hae] with y hy
    obtain ⟨h1,h2,h3,h4⟩ := hrow y hy.1 hy.2
    exact slice_squared (abs_pos.mpr (sub_ne_zero.mpr hy.2)) hC hD (hf0 y) h1 h2 h3 h4
  apply (integrable_prod_iff hm).mpr
  refine ⟨hs.mono (fun y h => h.1),?_⟩
  have hdom := (height_integrable has hsb).const_mul (factor * (Real.sqrt C + Real.sqrt D))
  apply hdom.mono' hm.norm.integral_prod_right'
  filter_upwards [hs] with y hy
  have hpos : 0 ≤ ∫ x, weighted s f (y,x) ∂cube := integral_nonneg (fun x => hnon (y,x))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hnon _),abs_of_nonneg hpos] using hy.2

end Input3HolderJoint

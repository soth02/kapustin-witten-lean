import Input3MovingNormalRows
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Input3HolderRadial
open scoped Interval
set_option autoImplicit false
noncomputable section
namespace Input3MovingNormal

/-- Integrating a fixed nonnegative output mask against a moving Banach-valued slice.
Both changes of integration order use the actual Lebesgue cell. -/
theorem integrate_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f D : ℝ → Space → E) (w : Space → ℝ) (H : ℝ → Space → ℝ) {a b B : ℝ}
    (hab : a≤b) (hw : ∀ r, 0≤w r)
    (hF : IntegrableOn (fun r => w r*‖f b r-f a r‖) Input3SourceModes.Dcell)
    (hd : ∀ r t, t∈Icc a b → HasDerivAt (fun v => f v r) (D t r) t)
    (hDc : ∀ r, ContinuousOn (fun t => D t r) (Icc a b))
    (hHc : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ (univ : Set Space)))
    (hbound : ∀ r t, t ∈ Icc a b → w r*‖D t r‖ ≤ H t r)
    (hslice : ∀ t ∈ Icc a b, (∫ r in Input3SourceModes.Dcell, H t r) ≤ B) :
    (∫ r in Input3SourceModes.Dcell, w r*‖f b r-f a r‖) ≤ (b-a)*B := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ν := (volume : Measure Space).restrict Input3SourceModes.Dcell
  let box : Set Space := Icc (fun _ => -3) (fun _ => 3)
  have hsub : Input3SourceModes.Dcell ⊆ box := fun r hr =>
    ⟨fun j => (hr j (mem_univ _)).1,fun j => (hr j (mem_univ _)).2.le⟩
  have hprod : Integrable (Function.uncurry H) (μ.prod ν) := by
    change Integrable _ (((volume : Measure ℝ).restrict (Ioc a b)).prod ((volume : Measure Space).restrict Input3SourceModes.Dcell))
    rw [Measure.prod_restrict]
    apply ((hHc.mono (prod_mono_right (subset_univ box))).integrableOn_compact
      (isCompact_Icc.prod (show IsCompact box from isCompact_Icc))).mono_set
    exact prod_mono Ioc_subset_Icc_self hsub
  have hi (r : Space) : IntegrableOn (fun t => H t r) (Ioc a b) := by
    have hcont := hHc.comp (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun t => (t,r)) (Icc a b) (Icc a b ×ˢ (univ : Set Space)) from fun t ht => ⟨ht,mem_univ r⟩)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have point (r : Space) : w r*‖f b r-f a r‖ ≤ ∫ t in Ioc a b,H t r := by
    have hc : ContinuousOn (fun t => D t r) [[a,b]] := by rw [uIcc_of_le hab];exact hDc r
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd r t (by rwa [uIcc_of_le hab] at ht))
      hc.intervalIntegrable
    rw [intervalIntegral.integral_of_le hab] at hft
    rw [←hft]
    have h := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (μ:=μ) (fun t => D t r)) (hw r)
    change w r*‖∫ t in Ioc a b,D t r‖ ≤ w r*∫ t in Ioc a b, ‖D t r‖ at h
    apply h.trans
    rw [←integral_const_mul]
    apply setIntegral_mono_on (((hDc r).norm.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self |>.const_mul _)
      (hi r) measurableSet_Ioc
    exact fun t ht => hbound r t ⟨ht.1.le,ht.2⟩
  calc
    _ ≤ ∫ r, ∫ t,H t r ∂μ ∂ν := integral_mono hF hprod.integral_prod_right point
    _ = ∫ t, ∫ r,H t r ∂ν ∂μ := (integral_integral_swap hprod).symm
    _ ≤ ∫ _t in Ioc a b,B := by
      apply setIntegral_mono_on hprod.integral_prod_left (integrableOn_const.2 (Or.inr (by simp))) measurableSet_Ioc
      exact fun t ht => hslice t ⟨ht.1.le,ht.2⟩
    _ = _ := by simp [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),hab]

end Input3MovingNormal

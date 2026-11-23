import KerRealRestrictedPolar1163
import Input1GoodRadius
set_option autoImplicit false
noncomputable section
open MeasureTheory Set KWKerRealSourceBindCore717
open scoped ENNReal Topology
namespace Input1PolarShell

private theorem radii {K : Set Space} (hK : IsCompact K)
    (hu : K ⊆ {x : Space | 0 < x 2}) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ x ∈ K, a < ‖x‖ ∧ ‖x‖ ≤ b := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,1,zero_lt_one,le_rfl,by simp [h]⟩
  obtain ⟨x,hx,hxmin⟩ := hK.exists_isMinOn h continuous_norm.continuousOn
  obtain ⟨y,hy,hymax⟩ := hK.exists_isMaxOn h continuous_norm.continuousOn
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; simpa using hu hx)
  refine ⟨‖x‖/2,‖y‖,half_pos hxpos,(half_lt_self hxpos).le.trans (hymax hx),?_⟩
  exact fun z hz => ⟨(half_lt_self hxpos).trans_le (hxmin hz),hymax hz⟩

/-- Bounded transfer from the original upper-sphere area to every actual compact
subset of the positive half-space, for an arbitrary continuous radial majorant. -/
theorem mass_bound (K : Set Space) (hK : IsCompact K) (hu : K ⊆ {x : Space | 0 < x 2})
    (w : ℝ → ℝ) (hw : ContinuousOn w (Ioi 0)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (G : Space → V) (f : Sphere → V),
      Measurable (K.indicator (fun x => ‖G x‖ₑ ^ 2)) →
      (∀ (r : ℝ), 0 < r → ∀ p : Sphere, r • p.val ∈ K →
        ‖G (r • p.val)‖ ≤ |w r| * ‖f p‖) →
      (∫⁻ x in K, ‖G x‖ₑ ^ 2) ≤ C * ∫⁻ p, ‖f p‖ₑ ^ 2 ∂area := by
  obtain ⟨a,b,ha,hab,hann⟩ := radii hK hu
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (hw.abs.mono (show Icc a b ⊆ Ioi 0 from fun y hy => ha.trans_le hy.1))
  let M := |w t|
  let D := ENNReal.ofReal (b^2) * (ENNReal.ofReal M)^2
  let L := (volume : Measure ℝ) (Icc a b)
  have hL : L ≠ ⊤ := (isCompact_Icc.measure_lt_top).ne
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [pow_two]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  refine ⟨D * L, ENNReal.mul_ne_top hD hL, ?_⟩
  intro G f hG hray
  let g (x : Space) := ‖G x‖ₑ ^ 2
  let S := {x : Space | 0 < x 2 ∧ a < ‖x‖}
  have hS : MeasurableSet S :=
    (isOpen_lt (show Continuous (fun _ : Space => (0 : ℝ)) from continuous_const)
        (EuclideanSpace.proj (2 : Fin 3)).continuous).measurableSet.inter
      (isOpen_lt (show Continuous (fun _ : Space => a) from continuous_const) continuous_norm).measurableSet
  have hKS : K ⊆ S := fun x hx => ⟨hu hx,(hann x hx).1⟩
  have hin : S.indicator (K.indicator g) = K.indicator g := by
    ext x
    by_cases hx : x ∈ K
    · simp [hx,hKS hx]
    · simp [hx]
  calc
    (∫⁻ x in K, g x) = ∫⁻ x in S, K.indicator g x := by
      rw [← lintegral_indicator hS,hin,lintegral_indicator hK.measurableSet]
    _ = ∫⁻ p : Sphere, ∫⁻ r in Ioi a, ENNReal.ofReal (r^2) * K.indicator g (r • p.val) ∂volume ∂area :=
      KerRealCylinderPolarMass1163.upper_exterior_polar a ha _ hG
    _ ≤ ∫⁻ p : Sphere, (D * L) * ‖f p‖ₑ^2 ∂area := by
      apply lintegral_mono
      intro p
      calc
        _ ≤ ∫⁻ r in Ioi a, (Icc a b).indicator (fun _ => D * ‖f p‖ₑ^2) r := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
          by_cases hk : r • p.val ∈ K
          · have hr0 : 0 < r := ha.trans hr
            have hun : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
            have hn : ‖r • p.val‖ = r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr0,hun,mul_one]
            have hrb : r ≤ b := hn ▸ (hann _ hk).2
            have hR : r ∈ Icc a b := ⟨hr.le,hrb⟩
            rw [indicator_of_mem hk,indicator_of_mem hR]
            have hbound := (hray r hr0 p hk).trans (mul_le_mul_of_nonneg_right (hmax hR) (norm_nonneg _))
            have he : ‖G (r • p.val)‖ₑ ≤ ENNReal.ofReal M * ‖f p‖ₑ := by
              simpa only [M,ENNReal.ofReal_mul (abs_nonneg _), ofReal_norm_eq_enorm] using
                ENNReal.ofReal_le_ofReal hbound
            have hr2 : r^2 ≤ b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hrb) (show 0 ≤ b+r by linarith)]
            calc
              _ ≤ ENNReal.ofReal (b^2) * ((ENNReal.ofReal M) * ‖f p‖ₑ)^2 :=
                mul_le_mul' (ENNReal.ofReal_le_ofReal hr2) (pow_le_pow_left' he 2)
              _ = D * ‖f p‖ₑ^2 := by rw [mul_pow,← mul_assoc]
          · rw [indicator_of_not_mem hk,mul_zero]
            exact zero_le _
        _ ≤ ∫⁻ r, (Icc a b).indicator (fun _ => D * ‖f p‖ₑ^2) r :=
          setLIntegral_le_lintegral _ _
        _ = (D * L) * ‖f p‖ₑ^2 := by
          rw [lintegral_indicator measurableSet_Icc,setLIntegral_const]
          ac_rfl
    _ = _ := lintegral_const_mul' (D * L) _ (ENNReal.mul_ne_top hD hL)

end Input1PolarShell
#print axioms Input1PolarShell.mass_bound

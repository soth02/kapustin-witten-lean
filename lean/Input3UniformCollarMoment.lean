import Input3UniformCollarSlice
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Set KWTargetPerturbation Input3UniformCollarSlice
set_option autoImplicit false
noncomputable section
namespace Input3UniformCollarMoment

/-- An evaluation-height-uniform absolute moment of every actual physical row.
The moving central cube uses width min(3,3 max(y,s)) inside a centered period cell. -/
theorem integral_bound :
    ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (p : Point), p ∈ KWMW272.Slab →
      let f := fun s : ℝ => slice i p s / s
      IntegrableOn f (Ioo 0 (p 3/2)) ∧ IntegrableOn f (Ioo (2*p 3) 4) ∧
        (∫ s in Ioo 0 (p 3/2), f s) + (∫ s in Ioo (2*p 3) 4, f s) ≤ B := by
  obtain ⟨C,hC,H⟩ := slice_bound
  refine ⟨C,hC,?_⟩
  intro i p hp f
  let y := p 3
  have hy : 0<y := hp.1
  have hy4 : y<4 := hp.2
  have hm : Measurable f := (slice_measurable i p).div measurable_id
  have hnon (s : ℝ) (hs : 0<s) : 0 ≤ f s := div_nonneg (slice_nonneg _ _ _) hs.le
  have hlo (s : ℝ) (hs : s ∈ Ioo 0 (y/2)) : f s ≤ C/y := by
    have hz : s<y := by linarith [hs.2]
    have h := H i p hp s hs.1 (hz.trans hy4) (Or.inl (by change 2*s≤y; linarith [hs.2]))
    change slice i p s ≤ C*(min y s/max y s) at h
    rw [min_eq_right hz.le,max_eq_left hz.le] at h
    apply (div_le_iff₀ hs.1).2
    convert h using 1
    ring
  have hih : IntegrableOn (fun _ : ℝ => C/y) (Ioo 0 (y/2)) volume :=
    integrableOn_const.2 (Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
  have hli : IntegrableOn f (Ioo 0 (y/2)) volume := by
    apply hih.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hnon s hs.1)] using hlo s hs
  have hlm := setIntegral_mono_on hli hih measurableSet_Ioo hlo
  rw [setIntegral_const,Real.volume_real_Ioo_of_le (by linarith),smul_eq_mul,sub_zero] at hlm
  have hlm' : (∫ s in Ioo 0 (y/2), f s) ≤ C/2 := hlm.trans_eq (by field_simp; ring)
  let g := fun s : ℝ => C*y*s^(-(2:ℝ))
  have hgi : IntegrableOn g (Ioi (2*y)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ)< -1) (by positivity)).const_mul (C*y)
  have hsub : Ioo (2*y) 4 ⊆ Ioi (2*y) := fun _ h => h.1
  have hgi' := hgi.mono_set hsub
  have hhi (s : ℝ) (hs : s ∈ Ioo (2*y) 4) : f s ≤ g s := by
    have hys : y<s := by linarith [hs.1]
    have hs0 := hy.trans hys
    have h := H i p hp s hs0 hs.2 (Or.inr hs.1.le)
    change slice i p s ≤ C*(min y s/max y s) at h
    rw [min_eq_left hys.le,max_eq_right hys.le] at h
    dsimp [g]
    rw [Real.rpow_neg hs0.le,Real.rpow_two]
    apply (div_le_iff₀ hs0).2
    apply h.trans_eq
    field_simp
    ring
  have hui : IntegrableOn f (Ioo (2*y) 4) volume := by
    apply hgi'.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0 : 0<s := by linarith [hs.1]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hnon s hs0)] using hhi s hs
  have hum := setIntegral_mono_on hui hgi' measurableSet_Ioo hhi
  have hpos : 0 ≤ᶠ[ae (volume.restrict (Ioi (2*y)))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0<s := by have h : 2*y<s := hs; linarith
    dsimp [g]; positivity
  have hu' := hum.trans (setIntegral_mono_set hgi hpos (Filter.Eventually.of_forall hsub))
  have he : (∫ s in Ioi (2*y), g s) = C/2 := by
    dsimp only [g]
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) (by positivity)]
    norm_num
    rw [Real.rpow_neg_one]
    field_simp
    ring
  exact ⟨hli,hui,by linarith [hlm',hu'.trans_eq he]⟩

end Input3UniformCollarMoment

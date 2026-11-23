import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

open MeasureTheory

namespace Input2PoleEnergy459

theorem pole_change_of_variables {F : Type} [NormedAddCommGroup F] (v : ℝ → F)
    {a d : ℝ} (ha : 0 < a) (had : a ≤ d) (hd1 : d < 1)
    (hv : ContinuousOn v (Set.Ioo 0 1)) :
    ∫ b in (Real.sqrt (1 - d ^ 2))..(Real.sqrt (1 - a ^ 2)), b * ‖v b‖ ^ 2 =
      ∫ r in a..d, r * ‖v (Real.sqrt (1 - r ^ 2))‖ ^ 2 := by
  have hdd : a ≤ d := by linarith
  have huIcc : Set.uIcc a d = Set.Icc a d := Set.uIcc_of_le hdd
  -- `1 - r ^ 2 ≥ 1 - d ^ 2 > 0` on the closed interval
  have hpos : ∀ r ∈ Set.Icc a d, 0 < 1 - r ^ 2 := by
    intro r hr
    have h1 : 0 ≤ r := by linarith [hr.1]
    have h2 : r ≤ d := hr.2
    nlinarith
  have hsqrt_pos : ∀ r ∈ Set.Icc a d, 0 < Real.sqrt (1 - r ^ 2) := fun r hr =>
    Real.sqrt_pos.mpr (hpos r hr)
  -- (1) derivative of `f r = √(1 - r ^ 2)` is `-r / √(1 - r ^ 2)`
  have hderiv : ∀ r ∈ Set.uIcc a d,
      HasDerivAt (fun r : ℝ => Real.sqrt (1 - r ^ 2)) (-r / Real.sqrt (1 - r ^ 2)) r := by
    intro r hr
    rw [huIcc] at hr
    have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-((2 : ℕ) * r ^ (2 - 1))) r :=
      (hasDerivAt_pow 2 r).const_sub 1
    have h2 := h1.sqrt (hpos r hr).ne'
    have hne := (hsqrt_pos r hr).ne'
    convert h2 using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun r : ℝ => -r / Real.sqrt (1 - r ^ 2)) (Set.uIcc a d) := by
    apply ContinuousOn.div
    · exact continuous_neg.continuousOn
    · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
    · intro r hr
      rw [huIcc] at hr
      exact (hsqrt_pos r hr).ne'
  -- (2) the image of the interval lies in `Ioo 0 1`, where `v` is continuous
  have himage : (fun r : ℝ => Real.sqrt (1 - r ^ 2)) '' Set.uIcc a d ⊆ Set.Ioo 0 1 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [huIcc] at hr
    refine ⟨hsqrt_pos r hr, ?_⟩
    have hr0 : 0 < r := by linarith [hr.1]
    calc Real.sqrt (1 - r ^ 2) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (hpos r hr).le (by nlinarith)
      _ = 1 := Real.sqrt_one
  have hgcont : ContinuousOn (fun x : ℝ => x * ‖v x‖ ^ 2)
      ((fun r : ℝ => Real.sqrt (1 - r ^ 2)) '' Set.uIcc a d) :=
    (continuousOn_id.mul ((hv.norm.pow 2))).mono himage
  -- (3) the substitution lemma
  have key := intervalIntegral.integral_comp_mul_deriv' hderiv hcont hgcont
  have hcongr : (∫ x in a..d, ((fun x : ℝ => x * ‖v x‖ ^ 2) ∘
        (fun r : ℝ => Real.sqrt (1 - r ^ 2))) x * (-x / Real.sqrt (1 - x ^ 2))) =
      ∫ x in a..d, -(x * ‖v (Real.sqrt (1 - x ^ 2))‖ ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [huIcc] at hx
    have hne := (hsqrt_pos x hx).ne'
    simp only [Function.comp]
    field_simp
    ring
  rw [hcongr, intervalIntegral.integral_neg] at key
  rw [intervalIntegral.integral_symm, ← key, neg_neg]

theorem pole_energy_bound {F : Type} [NormedAddCommGroup F] (v : ℝ → F)
    (hv : ContinuousOn v (Set.Ioo (0 : ℝ) 1))
    (hL2 : IntegrableOn (fun b => ‖v b‖ ^ 2) (Set.Ioo (0 : ℝ) 1))
    {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∀ a ∈ Set.Ioc (0 : ℝ) d,
      (∫ r in a..d, r * ‖v (Real.sqrt (1 - r ^ 2))‖ ^ 2) ≤
        ∫ b in Set.Ioo (0 : ℝ) 1, ‖v b‖ ^ 2 := by
  intro a ha
  have had := ha.2
  have ha0 := ha.1
  have hdpos : 0 < 1 - d ^ 2 := by nlinarith
  have hapos : 0 < 1 - a ^ 2 := by nlinarith
  have hlo : 0 < Real.sqrt (1 - d ^ 2) := Real.sqrt_pos.mpr hdpos
  have hhi : Real.sqrt (1 - a ^ 2) < 1 := by
    calc Real.sqrt (1 - a ^ 2) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt hapos.le (by nlinarith)
         _ = 1 := Real.sqrt_one
  have hord : Real.sqrt (1 - d ^ 2) ≤ Real.sqrt (1 - a ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hsub : Set.Icc (Real.sqrt (1 - d ^ 2)) (Real.sqrt (1 - a ^ 2)) ⊆
      Set.Ioo (0 : ℝ) 1 := by
    intro b hb
    exact ⟨lt_of_lt_of_le hlo hb.1, lt_of_le_of_lt hb.2 hhi⟩
  have hsub' : Set.Ioc (Real.sqrt (1 - d ^ 2)) (Real.sqrt (1 - a ^ 2)) ⊆
      Set.Ioo (0 : ℝ) 1 := fun b hb => hsub ⟨hb.1.le, hb.2⟩
  have hweight : IntegrableOn (fun b => b * ‖v b‖ ^ 2)
      (Set.Ioc (Real.sqrt (1 - d ^ 2)) (Real.sqrt (1 - a ^ 2))) :=
    ((continuousOn_id.mul (hv.norm.pow 2)).mono hsub).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [← pole_change_of_variables v ha0 had hd1 hv, intervalIntegral.integral_of_le hord]
  calc
    _ ≤ ∫ b in Set.Ioc (Real.sqrt (1 - d ^ 2)) (Real.sqrt (1 - a ^ 2)), ‖v b‖ ^ 2 := by
      apply setIntegral_mono_on hweight (hL2.mono_set hsub') measurableSet_Ioc
      intro b hb
      exact mul_le_of_le_one_left (sq_nonneg _) (hsub' hb).2.le
    _ ≤ _ := setIntegral_mono_set hL2 (Filter.Eventually.of_forall (fun b => sq_nonneg ‖v b‖))
      (Filter.Eventually.of_forall hsub')

end Input2PoleEnergy459

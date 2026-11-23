import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Input2RoughFiniteDifference525

theorem two_point {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (S : K →L[ℂ] K) (hS : ∀ v w : K, ⟪S v, w⟫_ℂ = ⟪v, S w⟫_ℂ)
    (u x : ℝ → K) (s t : ℝ) (hs : x s = S (u s)) (ht : x t = S (u t)) :
    (⟪u t, x t⟫_ℂ).re - (⟪u s, x s⟫_ℂ).re =
      (⟪u t + u s, x t - x s⟫_ℂ).re := by
  rw [hs, ht]
  have hc : (⟪u t, S (u s)⟫_ℂ).re = (⟪u s, S (u t)⟫_ℂ).re := by
    rw [← hS (u t) (u s)]
    exact inner_re_symm (𝕜 := ℂ) (S (u t)) (u s)
  simp only [inner_add_left, inner_sub_right, Complex.add_re, Complex.sub_re]
  rw [hc]
  ring

theorem pairing_integrable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {μ : Measure ℝ} {u x : ℝ → K} (hu : MemLp u 2 μ) (hx : MemLp x 2 μ) :
    Integrable (fun r => (⟪u r, x r⟫_ℂ).re) μ := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (hu.toLp u) (hx.toLp x)
  have he : (fun r => ⟪(hu.toLp u) r, (hx.toLp x) r⟫_ℂ) =ᵐ[μ]
      (fun r => ⟪u r, x r⟫_ℂ) := by
    filter_upwards [hu.coeFn_toLp, hx.coeFn_toLp] with r hr hs
    rw [hr, hs]
  exact ((integrable_congr he).mp hi).re

theorem shifted_exceptional_set {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (S : K →L[ℂ] K) (u x : ℝ → K) (ρ h : ℝ)
    (hxS : ∀ᵐ R ∂(volume.restrict (Set.Ioo 0 ρ)), x R = S (u R)) :
    ∀ᵐ R ∂volume, (R ∈ Set.Ioo 0 ρ → x R = S (u R)) ∧
      (R + h ∈ Set.Ioo 0 ρ → x (R + h) = S (u (R + h))) := by
  have he := (ae_restrict_iff' measurableSet_Ioo).mp hxS
  exact he.and ((measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae he)

theorem scalar_shift_identity (q : ℝ → ℝ) (a c h : ℝ)
    (ha : a ≤ c) (hh : 0 ≤ h)
    (hq : IntervalIntegrable q volume a (c + h)) :
    (∫ R in a..c, h⁻¹ * (q (R + h) - q R)) =
      h⁻¹ * ((∫ R in c..c+h, q R) - ∫ R in a..a+h, q R) := by
  have subint : ∀ s t, a ≤ s → s ≤ t → t ≤ c+h → IntervalIntegrable q volume s t := by
    intro s t hs hst ht
    apply hq.mono_set
    rw [Set.uIcc_of_le hst, Set.uIcc_of_le (by linarith : a ≤ c+h)]
    intro r hr
    exact ⟨le_trans hs hr.1, le_trans hr.2 ht⟩
  have hi := subint a c le_rfl ha (by linarith)
  have hs := subint (a+h) (c+h) (by linarith) (by linarith) le_rfl
  have ht : IntervalIntegrable (fun r => q (r+h)) volume a c := by
    simpa using hs.comp_add_right h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ht hi,
    intervalIntegral.integral_comp_add_right]
  congr 1
  -- Use adjacent decompositions, valid whether the two short end intervals overlap.
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (subint a (a+h) le_rfl (by linarith) (by linarith)) hs
  have h2 := intervalIntegral.integral_add_adjacent_intervals hi
    (subint c (c+h) ha (by linarith) le_rfl)
  linarith

theorem integrated_finite_difference {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (hS : ∀ v w : K, ⟪S v, w⟫_ℂ = ⟪v, S w⟫_ℂ)
    (ρ : ℝ) (u g x : ℝ → K)
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 ρ)))
    (hg : ∀ a c : ℝ, 0 < a → a < c → c < ρ →
      MemLp g 2 (volume.restrict (Set.Ioo a c)))
    (hx : ContinuousOn x (Set.Ioo 0 ρ))
    (hxS : ∀ᵐ R ∂(volume.restrict (Set.Ioo 0 ρ)), x R = S (u R))
    (hprim : ∀ s t : ℝ, 0 < s → s < t → t < ρ → x t - x s = ∫ r in s..t, g r)
    (a c h : ℝ) (ha : 0 < a) (hac : a < c) (hh : 0 < h) (hch : c + h < ρ) :
    (∫ R in a..c, (⟪u (R + h) + u R, h⁻¹ • (∫ r in R..R + h, g r)⟫_ℂ).re) =
      h⁻¹ * ((∫ R in c..c + h, (⟪u R, x R⟫_ℂ).re) -
        ∫ R in a..a + h, (⟪u R, x R⟫_ℂ).re) := by
  let q : ℝ → ℝ := fun r => (⟪u r, x r⟫_ℂ).re
  have hxl : MemLp x 2 (volume.restrict (Set.Ioo 0 ρ)) :=
    (S.comp_memLp' hu).ae_eq (by
      filter_upwards [hxS] with r hr
      exact hr.symm)
  have hqi := pairing_integrable hu hxl
  have hq : IntervalIntegrable q volume a (c+h) := by
    apply IntegrableOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith : a ≤ c+h)]
    exact hqi.mono_measure (Measure.restrict_mono_set _ (by
      intro r hr
      exact ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hch⟩))
  calc
    _ = ∫ R in a..c, h⁻¹ * (q (R+h) - q R) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [shifted_exceptional_set S u x ρ h hxS] with R hR
      intro hRc
      rw [Set.uIoc_of_le hac.le] at hRc
      have hr : 0 < R := lt_trans ha hRc.1
      have hrh : R+h < ρ := lt_of_le_of_lt (add_le_add_right hRc.2 h) hch
      have hrt : R < R+h := by linarith
      have he := two_point S hS u x R (R+h)
        (hR.1 ⟨hr, by linarith⟩) (hR.2 ⟨by linarith, hrh⟩)
      rw [← hprim R (R+h) hr hrt hrh]
      simp only [inner_smul_right_eq_smul, Complex.smul_re, smul_eq_mul]
      change h⁻¹ * (⟪u (R+h) + u R, x (R+h) - x R⟫_ℂ).re = _
      rw [← he]
    _ = _ := scalar_shift_identity q a c h hac.le hh.le hq

end Input2RoughFiniteDifference525

import KerRealRadialPotentialAgreement1068
import KerRealRadialAverageScaleOrder1064
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace KerRealScalarPotentialEnvelope1073

/-- Smoothness of the scaled profile `t ↦ (a ^ 3)⁻¹ * b (t / a ^ 2) / c` for globally smooth `b`. -/
theorem contDiff_scaled_profile
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (c a : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => (a ^ 3)⁻¹ * b (t / a ^ 2) / c) :=
  (contDiff_const.mul (hb.comp (contDiff_id.div_const (a ^ 2)))).div_const c

/-- Compact-interval integrability of `radialA` applied to a single scaled profile on any `u..w`. -/
theorem intervalIntegrable_radialA_scaled
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (c a u w : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => KerRealRadialSolve1027.radialA
        (fun x : ℝ => (a ^ 3)⁻¹ * b (x / a ^ 2) / c) t)
      volume u w :=
  (KerRealRadialSolve1027.contDiff_radialA _
    (contDiff_scaled_profile b hb c a)).continuous.intervalIntegrable u w

/-- Compact-interval integrability of `radialA` applied to the two-scale difference profile on `u..w`. -/
theorem intervalIntegrable_radialA_diff
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (c epsilon delta u w : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => KerRealRadialSolve1027.radialA
        (fun x : ℝ =>
          (epsilon ^ 3)⁻¹ * b (x / epsilon ^ 2) / c -
            (delta ^ 3)⁻¹ * b (x / delta ^ 2) / c) t)
      volume u w :=
  (KerRealRadialSolve1027.contDiff_radialA _
    ((contDiff_scaled_profile b hb c epsilon).sub
      (contDiff_scaled_profile b hb c delta))).continuous.intervalIntegrable u w

/-- First discriminator: reversing the endpoints of the original `radialP` and applying
`KerRealNamedPotentialIdentity1063.radialA_sub` rewrites
`radialP (h epsilon - h delta) (epsilon ^ 2) s` as
`∫ t in s..(epsilon ^ 2), radialA (h delta) t - radialA (h epsilon) t` at every real `s`. -/
theorem radialP_diff_eq_integral_radialA_sub
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (c epsilon delta s : ℝ) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2) s =
      ∫ t in s..(epsilon ^ 2),
        KerRealRadialSolve1027.radialA (h delta) t -
          KerRealRadialSolve1027.radialA (h epsilon) t := by
  dsimp only
  let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
  have hcont_eps : Continuous (h epsilon) :=
    KerRealScaledRadialCumulative1062.continuous_scaled_profile b hb c epsilon
  have hcont_del : Continuous (h delta) :=
    KerRealScaledRadialCumulative1062.continuous_scaled_profile b hb c delta
  rw [KerRealRadialSolve1027.radialP,
    intervalIntegral.integral_symm s (epsilon ^ 2),
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _ht
  dsimp only
  have hsub := KerRealNamedPotentialIdentity1063.radialA_sub (h epsilon) (h delta) hcont_eps hcont_del t
  linarith

/-- Every `t ∈ Set.uIcc s (epsilon ^ 2)` is strictly positive when `0 < epsilon` and `0 < s`. -/
theorem pos_of_mem_uIcc_sq
    (epsilon s t : ℝ) (he : 0 < epsilon) (hs : 0 < s)
    (ht : t ∈ Set.uIcc s (epsilon ^ 2)) : 0 < t := by
  have he2 : 0 < epsilon ^ 2 := sq_pos_of_pos he
  rcases le_total s (epsilon ^ 2) with hse | hes
  · rw [Set.uIcc_of_le hse] at ht
    exact hs.trans_le ht.1
  · rw [Set.uIcc_of_ge hes] at ht
    exact he2.trans_le ht.1

/-- Continuity of `t ↦ J / (4 * c * t * √t)` on `Set.uIcc s (epsilon ^ 2)` for `0 < c, epsilon, s`. -/
theorem continuousOn_limit_quotient_uIcc
    (J c epsilon s : ℝ) (hc : 0 < c) (he : 0 < epsilon) (hs : 0 < s) :
    ContinuousOn (fun t : ℝ => J / (4 * c * t * Real.sqrt t))
      (Set.uIcc s (epsilon ^ 2)) := by
  refine continuousOn_const.div₀
    (((continuous_const.mul continuous_id).mul Real.continuous_sqrt).continuousOn) ?_
  intro t ht
  exact (KerRealRadialAverageTail1065.pos_four_mul_c_mul_s_mul_sqrt_s c t hc
    (pos_of_mem_uIcc_sq epsilon s t he hs ht)).ne'

/-- Explicit compact-interval integrability of `t ↦ J / (4 * c * t * √t)` on `s..(epsilon ^ 2)`
for `0 < c, epsilon, s`. -/
theorem intervalIntegrable_limit_quotient
    (J c epsilon s : ℝ) (hc : 0 < c) (he : 0 < epsilon) (hs : 0 < s) :
    IntervalIntegrable (fun t : ℝ => J / (4 * c * t * Real.sqrt t))
      volume s (epsilon ^ 2) :=
  (continuousOn_limit_quotient_uIcc J c epsilon s hc he hs).intervalIntegrable

/-- Explicit compact-interval integrability of the limiting integrand
`t ↦ J / (4 * c * t * √t) - radialA (h epsilon) t` on `s..(epsilon ^ 2)` for `0 < c, epsilon, s`. -/
theorem intervalIntegrable_limit_integrand
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (c epsilon s : ℝ) (hc : 0 < c) (he : 0 < epsilon) (hs : 0 < s) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    IntervalIntegrable
      (fun t : ℝ => J / (4 * c * t * Real.sqrt t) -
        KerRealRadialSolve1027.radialA (h epsilon) t)
      volume s (epsilon ^ 2) := by
  dsimp only
  exact (intervalIntegrable_limit_quotient
    (∫ v in (0 : ℝ)..1, Real.sqrt v * b v) c epsilon s hc he hs).sub
    (intervalIntegrable_radialA_scaled b hb c epsilon s (epsilon ^ 2))

/-- Exact antiderivative evaluation on `s..(epsilon ^ 2)` for `0 < c, epsilon, s`:
`∫ t in s..(epsilon ^ 2), J / (4 * c * t * √t) = J / (2 * c * √s) - J / (2 * c * √(epsilon ^ 2))`. -/
theorem integral_limit_quotient_eq
    (J c epsilon s : ℝ) (hc : 0 < c) (he : 0 < epsilon) (hs : 0 < s) :
    (∫ t in s..(epsilon ^ 2), J / (4 * c * t * Real.sqrt t)) =
      J / (2 * c * Real.sqrt s) - J / (2 * c * Real.sqrt (epsilon ^ 2)) := by
  have hfun : (fun y : ℝ => -(J / (2 * c * Real.sqrt y))) =
      fun y : ℝ => -(J / (2 * c)) * (Real.sqrt y)⁻¹ := by
    funext y
    rw [← div_div, div_eq_mul_inv, neg_mul]
  have hderiv : ∀ t ∈ Set.uIcc s (epsilon ^ 2),
      HasDerivAt (fun y : ℝ => -(J / (2 * c * Real.sqrt y)))
        (J / (4 * c * t * Real.sqrt t)) t := by
    intro t ht
    have ht_pos : 0 < t := pos_of_mem_uIcc_sq epsilon s t he hs ht
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hsq_ne : Real.sqrt t ≠ 0 := hsq_pos.ne'
    rw [hfun]
    have h1 := ((Real.hasDerivAt_sqrt ht_ne).inv hsq_ne).const_mul (-(J / (2 * c)))
    convert h1 using 1
    rw [Real.sq_sqrt ht_pos.le]
    have hden : (4 * c * t * Real.sqrt t : ℝ) = (2 * c) * (2 * Real.sqrt t) * t := by ring
    rw [hden, ← div_div, ← div_div]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_limit_quotient J c epsilon s hc he hs)
  rw [hftc]
  ring

/-- Exterior vanishing of `radialP (h epsilon - h delta) (epsilon ^ 2) s` when `epsilon ^ 2 ≤ s`,
via saturation at both scales `epsilon` and `delta`. -/
theorem radialP_diff_eq_zero_of_sq_le
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta s : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon) (hes : epsilon ^ 2 ≤ s) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2) s = 0 := by
  dsimp only
  let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
  have he2 : 0 < epsilon ^ 2 := sq_pos_of_pos he
  have hde2 : delta ^ 2 ≤ epsilon ^ 2 := by nlinarith
  have hcont_eps : Continuous (h epsilon) :=
    KerRealScaledRadialCumulative1062.continuous_scaled_profile b hb c epsilon
  have hcont_del : Continuous (h delta) :=
    KerRealScaledRadialCumulative1062.continuous_scaled_profile b hb c delta
  rw [KerRealRadialSolve1027.radialP,
    intervalIntegral.integral_congr (g := fun _ : ℝ => (0 : ℝ)) ?_]
  · exact intervalIntegral.integral_zero
  · intro t ht
    rw [Set.uIcc_of_le hes] at ht
    have ht_pos : 0 < t := he2.trans_le ht.1
    have hdt : delta ^ 2 ≤ t := hde2.trans ht.1
    have hsub := KerRealNamedPotentialIdentity1063.radialA_sub (h epsilon) (h delta) hcont_eps hcont_del t
    have hsat_eps := KerRealRadialPotentialAgreement1068.radialA_eq_limit_of_sq_le
      b hb hn hb0 hsupp c epsilon t hc he ht_pos ht.1
    have hsat_del := KerRealRadialPotentialAgreement1068.radialA_eq_limit_of_sq_le
      b hb hn hb0 hsupp c delta t hc hd ht_pos hdt
    dsimp only at hsub hsat_eps hsat_del ⊢
    linarith

theorem scalar_potential_envelope
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta s : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon) (hs : 0 < s) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let F : ℝ := KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2) s
    let G : ℝ := if 0 < s ∧ s < epsilon ^ 2 then
      ∫ t in s..(epsilon ^ 2), J / (4 * c * t * Real.sqrt t) -
        KerRealRadialSolve1027.radialA (h epsilon) t else 0
    IntervalIntegrable (fun t => KerRealRadialSolve1027.radialA
      (fun x => h epsilon x - h delta x) t) volume s (epsilon ^ 2) ∧
    IntervalIntegrable (fun t => J / (4 * c * t * Real.sqrt t) -
      KerRealRadialSolve1027.radialA (h epsilon) t) volume s (epsilon ^ 2) ∧
    0 ≤ F ∧ F ≤ G ∧ G ≤ J / (2 * c * Real.sqrt s) ∧
    (epsilon ^ 2 ≤ s → F = 0 ∧ G = 0) := by
  dsimp only
  let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
  let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
  have hint_diff :
      IntervalIntegrable (fun t => KerRealRadialSolve1027.radialA
        (fun x => h epsilon x - h delta x) t) volume s (epsilon ^ 2) :=
    intervalIntegrable_radialA_diff b hb c epsilon delta s (epsilon ^ 2)
  have hint_lim :
      IntervalIntegrable (fun t => J / (4 * c * t * Real.sqrt t) -
        KerRealRadialSolve1027.radialA (h epsilon) t) volume s (epsilon ^ 2) :=
    intervalIntegrable_limit_integrand b hb c epsilon s hc he hs
  have hJ_nonneg : 0 ≤ J :=
    KerRealRadialAverageTail1065.cumulative_mass_nonneg b hn 1 zero_le_one
  have hbound_nonneg : 0 ≤ J / (2 * c * Real.sqrt s) :=
    div_nonneg hJ_nonneg (mul_pos (mul_pos two_pos hc) (Real.sqrt_pos.mpr hs)).le
  have hexterior :
      epsilon ^ 2 ≤ s →
        KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2) s = 0 ∧
        (if 0 < s ∧ s < epsilon ^ 2 then
          ∫ t in s..(epsilon ^ 2), J / (4 * c * t * Real.sqrt t) -
            KerRealRadialSolve1027.radialA (h epsilon) t else 0) = 0 := by
    intro hes
    refine ⟨radialP_diff_eq_zero_of_sq_le b hb hn hb0 hsupp c epsilon delta s hc he hd hde hes, ?_⟩
    have hnot : ¬ (0 < s ∧ s < epsilon ^ 2) := fun hcond => (not_lt_of_ge hes) hcond.2
    exact if_neg hnot
  refine ⟨hint_diff, hint_lim, ?_⟩
  rcases lt_or_le s (epsilon ^ 2) with hse | hes
  · have hcond : 0 < s ∧ s < epsilon ^ 2 := ⟨hs, hse⟩
    have hF_eq :
        KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2) s =
          ∫ t in s..(epsilon ^ 2),
            KerRealRadialSolve1027.radialA (h delta) t -
              KerRealRadialSolve1027.radialA (h epsilon) t :=
      radialP_diff_eq_integral_radialA_sub b hb c epsilon delta s
    have hint_sub :
        IntervalIntegrable
          (fun t : ℝ =>
            KerRealRadialSolve1027.radialA (h delta) t -
              KerRealRadialSolve1027.radialA (h epsilon) t)
          volume s (epsilon ^ 2) :=
      (intervalIntegrable_radialA_scaled b hb c delta s (epsilon ^ 2)).sub
        (intervalIntegrable_radialA_scaled b hb c epsilon s (epsilon ^ 2))
    have hint_quot :
        IntervalIntegrable (fun t : ℝ => J / (4 * c * t * Real.sqrt t))
          volume s (epsilon ^ 2) :=
      intervalIntegrable_limit_quotient J c epsilon s hc he hs
    have hF_nonneg :
        0 ≤ KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2) s := by
      rw [hF_eq]
      apply intervalIntegral.integral_nonneg hse.le
      intro t ht
      have ht_pos : 0 < t := hs.trans_le ht.1
      have hord := KerRealRadialAverageScaleOrder1064.scaled_radialA_antitone_scale
        b hb hn hb0 hsupp c epsilon delta t hc he hd hde ht_pos
      exact sub_nonneg.mpr hord
    have hFG :
        KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2) s ≤
          if 0 < s ∧ s < epsilon ^ 2 then
            ∫ t in s..(epsilon ^ 2), J / (4 * c * t * Real.sqrt t) -
              KerRealRadialSolve1027.radialA (h epsilon) t else 0 := by
      rw [hF_eq, if_pos hcond]
      apply intervalIntegral.integral_mono_on hse.le hint_sub hint_lim
      intro t ht
      have ht_pos : 0 < t := hs.trans_le ht.1
      have henv_del := (KerRealRadialAverageTail1065.radial_average_mass_envelope
        b hb hn hb0 hsupp c delta t hc hd ht_pos).2.1
      exact sub_le_sub_right henv_del (KerRealRadialSolve1027.radialA (h epsilon) t)
    have hG_upper :
        (if 0 < s ∧ s < epsilon ^ 2 then
          ∫ t in s..(epsilon ^ 2), J / (4 * c * t * Real.sqrt t) -
            KerRealRadialSolve1027.radialA (h epsilon) t else 0) ≤
          J / (2 * c * Real.sqrt s) := by
      rw [if_pos hcond]
      have hle_quot :
          (∫ t in s..(epsilon ^ 2), J / (4 * c * t * Real.sqrt t) -
            KerRealRadialSolve1027.radialA (h epsilon) t) ≤
          ∫ t in s..(epsilon ^ 2), J / (4 * c * t * Real.sqrt t) := by
        apply intervalIntegral.integral_mono_on hse.le hint_lim hint_quot
        intro t ht
        have ht_pos : 0 < t := hs.trans_le ht.1
        have henv_eps := (KerRealRadialAverageTail1065.radial_average_mass_envelope
          b hb hn hb0 hsupp c epsilon t hc he ht_pos).1
        exact sub_le_self _ henv_eps
      have hquot_eval := integral_limit_quotient_eq J c epsilon s hc he hs
      have htail_nonneg : 0 ≤ J / (2 * c * Real.sqrt (epsilon ^ 2)) :=
        div_nonneg hJ_nonneg
          (mul_pos (mul_pos two_pos hc) (Real.sqrt_pos.mpr (sq_pos_of_pos he))).le
      linarith
    exact ⟨hF_nonneg, hFG, hG_upper, hexterior⟩
  · obtain ⟨hF0, hG0⟩ := hexterior hes
    refine ⟨?_, ?_, ?_, hexterior⟩
    · rw [hF0]
    · rw [hF0, hG0]
    · rw [hG0]
      exact hbound_nonneg
end KerRealScalarPotentialEnvelope1073

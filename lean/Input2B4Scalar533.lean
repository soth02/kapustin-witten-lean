import Input2Scalarassembly1514
import Input2WeightedEnergy525

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Input2B4Scalar533

/-- Helper: a function integrable on `Ioo 0 ρ` is integrable on every `Icc a c`
with `0 < a` and `c < ρ`. -/
theorem integrableOn_Icc_of_Ioo (ρ a c : ℝ) (k : ℝ → ℝ)
    (hk : IntegrableOn k (Set.Ioo 0 ρ)) (ha : 0 < a) (hc : c < ρ) :
    IntegrableOn k (Set.Icc a c) :=
  hk.mono_set (fun _ hx => ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hc⟩)

/-- Helper: a continuous multiplier times an integrable function on `Icc a c`
is interval integrable on `a..c`. -/
theorem intervalIntegrable_mul_of_Icc (a c : ℝ) (g k : ℝ → ℝ) (hac : a ≤ c)
    (hg : ContinuousOn g (Set.Icc a c)) (hk : IntegrableOn k (Set.Icc a c)) :
    IntervalIntegrable (fun x => g x * k x) volume a c := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hac]
  exact hk.continuousOn_mul hg isCompact_Icc

/-- Helper: full measure of `G` in `Ioo 0 ρ`, as an a.e. statement. -/
theorem ae_mem_of_null_diff (ρ : ℝ) (G : Set ℝ)
    (hGfull : volume (Set.Ioo 0 ρ \ G) = 0) :
    ∀ᵐ R ∂(volume.restrict (Set.Ioo 0 ρ)), R ∈ G := by
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  convert hGfull using 2
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_diff, _root_.not_imp]

/-- Helper: a good radius strictly between `ρ/2` and `ρ`. -/
theorem exists_good_radius (ρ : ℝ) (hρ : 0 < ρ) (G : Set ℝ)
    (hGfull : volume (Set.Ioo 0 ρ \ G) = 0) :
    ∃ b ∈ G, ρ / 2 < b ∧ b < ρ := by
  by_contra hne
  push_neg at hne
  have hsub : Set.Ioo (ρ / 2) ρ ⊆ Set.Ioo 0 ρ \ G := by
    intro x hx
    refine ⟨⟨by linarith [hx.1], hx.2⟩, fun hxG => ?_⟩
    have := hne x hxG hx.1
    linarith [hx.2]
  have h0 := measure_mono_null hsub hGfull
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- Helper: the weighted comparison (ω = R^p) on good radii `a < c ≤ b < ρ`. -/
theorem weighted_comparison (ρ p : ℝ) (hp : 1 ≤ p)
    (q f e h : ℝ → ℝ) (G : Set ℝ)
    (hG : G ⊆ Set.Ioo 0 ρ) (hGfull : volume (Set.Ioo 0 ρ \ G) = 0)
    (hf : ∀ a c : ℝ, 0 < a → a < c → c < ρ → IntegrableOn f (Set.Ioo a c))
    (hunw : ∀ a ∈ G, ∀ c ∈ G, a < c → q c - q a = ∫ R in a..c, f R)
    (hfle : ∀ᵐ R ∂(volume.restrict (Set.Ioo 0 ρ)), f R ≤ -(p * e R) / R + h R)
    (hh0 : ∀ R ∈ Set.Ioo 0 ρ, 0 ≤ h R)
    (hhint : IntegrableOn h (Set.Ioo 0 ρ))
    (hqe : ∀ R ∈ G, |q R| ≤ e R)
    (a c : ℝ) (ha : a ∈ G) (hc : c ∈ G) (ha0 : 0 < a) (hac : a < c) (hcρ : c < ρ) :
    c ^ p * q c - a ^ p * q a ≤ ∫ R in a..c, R ^ p * h R := by
  have hω : ∀ t ∈ Set.Ioo 0 ρ,
      HasDerivAt (fun R : ℝ => R ^ p) ((fun R : ℝ => p * R ^ (p - 1)) t) t :=
    fun t ht => Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht.1))
  have hω' : ContinuousOn (fun R : ℝ => p * R ^ (p - 1)) (Set.Ioo 0 ρ) :=
    continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx.1)))
  have hW : c ^ p * q c - a ^ p * q a =
      ∫ R in a..c, (R ^ p * f R + p * R ^ (p - 1) * q R) :=
    Input2WeightedEnergy525.weighted_of_unweighted ρ q f (fun R => R ^ p)
      (fun R => p * R ^ (p - 1)) G hG hGfull hf hω hω' hunw a ha c hc hac
  rw [hW]
  have hIcc : Set.Icc a c ⊆ Set.Ioo 0 ρ :=
    fun x hx => ⟨lt_of_lt_of_le ha0 hx.1, lt_of_le_of_lt hx.2 hcρ⟩
  have hpow_cont : ContinuousOn (fun R : ℝ => R ^ p) (Set.Icc a c) :=
    ContinuousOn.rpow_const continuousOn_id
      (fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le ha0 hx.1)))
  have hRHS : IntervalIntegrable (fun R => R ^ p * h R) volume a c :=
    intervalIntegrable_mul_of_Icc a c (fun R => R ^ p) h hac.le hpow_cont
      (integrableOn_Icc_of_Ioo ρ a c h hhint ha0 hcρ)
  by_cases hI : IntervalIntegrable
      (fun R => R ^ p * f R + p * R ^ (p - 1) * q R) volume a c
  · apply intervalIntegral.integral_mono_ae_restrict hac.le hI hRHS
    have h1 := ae_restrict_of_ae_restrict_of_subset hIcc hfle
    have h2 := ae_restrict_of_ae_restrict_of_subset hIcc (ae_mem_of_null_diff ρ G hGfull)
    filter_upwards [h1, h2, self_mem_ae_restrict measurableSet_Icc] with R hR hRG hRI
    have hRpos : 0 < R := lt_of_lt_of_le ha0 hRI.1
    have hRp : 0 ≤ R ^ p := Real.rpow_nonneg hRpos.le p
    have hsub1 : R ^ (p - 1) = R ^ p / R := Real.rpow_sub_one hRpos.ne' p
    have hq : q R ≤ e R := (abs_le.mp (hqe R hRG)).2
    have hk1 : R ^ p * f R ≤ R ^ p * (-(p * e R) / R + h R) :=
      mul_le_mul_of_nonneg_left hR hRp
    have hk2 : p * R ^ (p - 1) * q R ≤ p * R ^ (p - 1) * e R :=
      mul_le_mul_of_nonneg_left hq
        (mul_nonneg (by linarith) (Real.rpow_nonneg hRpos.le _))
    have hk3 : R ^ p * (-(p * e R) / R + h R) + p * R ^ (p - 1) * e R = R ^ p * h R := by
      rw [hsub1]
      field_simp
      ring
    show R ^ p * f R + p * R ^ (p - 1) * q R ≤ R ^ p * h R
    linarith
  · rw [intervalIntegral.integral_undef hI]
    exact intervalIntegral.integral_nonneg hac.le
      (fun u hu => mul_nonneg (Real.rpow_nonneg (le_trans ha0.le hu.1) p) (hh0 u (hIcc hu)))

/-- Helper: the unweighted comparison (ω = 1) on good radii `a < c < ρ`. -/
theorem unweighted_comparison (ρ p : ℝ)
    (q f e h : ℝ → ℝ) (G : Set ℝ)
    (hf : ∀ a c : ℝ, 0 < a → a < c → c < ρ → IntegrableOn f (Set.Ioo a c))
    (hunw : ∀ a ∈ G, ∀ c ∈ G, a < c → q c - q a = ∫ R in a..c, f R)
    (hfle : ∀ᵐ R ∂(volume.restrict (Set.Ioo 0 ρ)), f R ≤ -(p * e R) / R + h R)
    (heint : IntegrableOn e (Set.Ioo 0 ρ))
    (hhint : IntegrableOn h (Set.Ioo 0 ρ))
    (a c : ℝ) (ha : a ∈ G) (hc : c ∈ G) (ha0 : 0 < a) (hac : a < c) (hcρ : c < ρ) :
    q c + p * ∫ R in a..c, e R / R ≤ q a + ∫ R in a..c, h R := by
  have hIcc : Set.Icc a c ⊆ Set.Ioo 0 ρ :=
    fun x hx => ⟨lt_of_lt_of_le ha0 hx.1, lt_of_le_of_lt hx.2 hcρ⟩
  have hfI : IntervalIntegrable f volume a c :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hac.le).2
      (integrableOn_Ioc_iff_integrableOn_Ioo.2 (hf a c ha0 hac hcρ))
  have hinv : ContinuousOn (fun R : ℝ => R⁻¹) (Set.Icc a c) :=
    continuousOn_inv₀.mono (fun x hx => ne_of_gt (lt_of_lt_of_le ha0 hx.1))
  have heR0 : IntervalIntegrable (fun R => R⁻¹ * e R) volume a c :=
    intervalIntegrable_mul_of_Icc a c (fun R => R⁻¹) e hac.le hinv
      (integrableOn_Icc_of_Ioo ρ a c e heint ha0 hcρ)
  have hfun : (fun R => e R / R) = fun R => R⁻¹ * e R := by
    funext R
    rw [div_eq_inv_mul]
  have heR : IntervalIntegrable (fun R => e R / R) volume a c := by
    rw [hfun]
    exact heR0
  have hhI : IntervalIntegrable h volume a c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hac.le).2
      (integrableOn_Icc_of_Ioo ρ a c h hhint ha0 hcρ)
  have hmono : ∫ R in a..c, f R ≤ ∫ R in a..c, ((-p) * (e R / R) + h R) := by
    apply intervalIntegral.integral_mono_ae_restrict hac.le hfI ((heR.const_mul (-p)).add hhI)
    have h1 := ae_restrict_of_ae_restrict_of_subset hIcc hfle
    filter_upwards [h1] with R hR
    have hr : -(p * e R) / R = (-p) * (e R / R) := by ring
    show f R ≤ (-p) * (e R / R) + h R
    linarith
  have hsplit : ∫ R in a..c, ((-p) * (e R / R) + h R) =
      (-p) * (∫ R in a..c, e R / R) + ∫ R in a..c, h R := by
    rw [intervalIntegral.integral_add (heR.const_mul (-p)) hhI,
      intervalIntegral.integral_const_mul]
  have hU := hunw a ha c hc hac
  linarith

theorem mass_of_unweighted_energy (ρ p : ℝ) (hρ : 0 < ρ) (hp : 1 ≤ p)
    (q f e h : ℝ → ℝ) (G : Set ℝ)
    (hG : G ⊆ Set.Ioo 0 ρ) (hGfull : volume (Set.Ioo 0 ρ \ G) = 0)
    (hf : ∀ a c : ℝ, 0 < a → a < c → c < ρ → IntegrableOn f (Set.Ioo a c))
    (hunw : ∀ a ∈ G, ∀ c ∈ G, a < c → q c - q a = ∫ R in a..c, f R)
    (hfle : ∀ᵐ R ∂(volume.restrict (Set.Ioo 0 ρ)), f R ≤ -(p * e R) / R + h R)
    (he0 : ∀ R ∈ Set.Ioo 0 ρ, 0 ≤ e R)
    (heint : IntegrableOn e (Set.Ioo 0 ρ))
    (hh0 : ∀ R ∈ Set.Ioo 0 ρ, 0 ≤ h R)
    (hhint : IntegrableOn h (Set.Ioo 0 ρ))
    (hqe : ∀ R ∈ G, |q R| ≤ e R) :
    ∫⁻ R in Set.Ioo 0 (ρ / 2), ENNReal.ofReal (e R / R) < ⊤ := by
  obtain ⟨b, hbG, hb2, hbρ⟩ := exists_good_radius ρ hρ G hGfull
  have hb : 0 < b := (hG hbG).1
  have hsubb : Set.Ioo 0 b ⊆ Set.Ioo 0 ρ := Set.Ioo_subset_Ioo_right hbρ.le
  have hmass := Input2Scalarassembly1514.mass_of_two_comparisons b p hb hp e h q G
    (measure_mono_null (Set.diff_subset_diff_left hsubb) hGfull) hbG
    (fun R hR => he0 R (hsubb hR)) (heint.mono_set hsubb)
    (fun R hR => hh0 R (hsubb hR)) (hhint.mono_set hsubb)
    (fun R hR => (abs_le.mp (hqe R hR)).1)
    (fun R hR => (abs_le.mp (hqe R hR)).2)
    (fun a ha c hc ha0 hac hcb =>
      weighted_comparison ρ p hp q f e h G hG hGfull hf hunw hfle hh0 hhint hqe
        a c ha hc ha0 hac (lt_of_le_of_lt hcb hbρ))
    (fun a ha c hc ha0 hac hcb =>
      unweighted_comparison ρ p q f e h G hf hunw hfle heint hhint
        a c ha hc ha0 hac (lt_of_le_of_lt hcb hbρ))
  exact lt_of_le_of_lt (lintegral_mono_set (Set.Ioo_subset_Ioo_right hb2.le)) hmass

end Input2B4Scalar533

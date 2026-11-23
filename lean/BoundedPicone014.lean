/-
Branch zero-bounded-picone-014, owned module (Z0-PIC-Lean).

The constant-two (k = 0) Picone identity on the FULL interval `Ioo 0 1`, with the
upper boundary controlled by BOUNDEDNESS of `F` alone.  The accepted
`PiconeFull007.full_interval_identity007` needs `|F| <= C * sqrt (1 - h^2)`, a decay
hypothesis the zero mode does not satisfy; here the only upper premise is
`|F h| <= C` on `Ioo rho 1`.  No `O(sqrt p)` value decay is assumed anywhere.

Imports: the accepted compact supplier `PiconeIntegral053` only.  No Census/audit
module and no actual-field module is imported; nothing here mentions the actual
angular density, a sign, or `CoreEnergyNonneg`.
-/
import PiconeIntegral053
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory

noncomputable section

namespace KWPicone014

open KWPicone053

/-! ### 1. The compact-interval step, taken from the accepted `053` supplier

`beta053 0 h = (1 - h^2)/h`, `alpha053 0 h = 1/h`, `lambda053 0 h = 2`. -/

/-- The `k = 0` compact identity in literal `p = 1 - h^2` form, on `0 < a <= b < 1`. -/
theorem compact_identity014 (F : ℝ → ℝ)
    (hFc : ContDiffOn ℝ (⊤ : ℕ∞) F (Set.Ioo (0:ℝ) 1))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (∫ h in a..b, (1 - h ^ 2) * (deriv F h) ^ 2)
      = (∫ h in a..b, ((1 - h ^ 2) * (deriv F h - F h / h) ^ 2 + 2 * (F h) ^ 2))
        + ((1 - b ^ 2) / b * (F b) ^ 2 - (1 - a ^ 2) / a * (F a) ^ 2) := by
  have hsub : Set.Icc a b ⊆ Set.Ioo (0:ℝ) 1 := by
    intro x hx
    exact ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
  have hsplit := (contDiffOn_infty_iff_deriv_of_isOpen (isOpen_Ioo (a := (0:ℝ)) (b := 1))).1 hFc
  have hz : ContinuousOn F (Set.Icc a b) := hFc.continuousOn.mono hsub
  have hzd : ContinuousOn (deriv F) (Set.Icc a b) := hsplit.2.continuousOn.mono hsub
  have hderiv : ∀ h ∈ Set.Icc a b, HasDerivAt F (deriv F h) h := by
    intro h hh
    have hmem : h ∈ Set.Ioo (0:ℝ) 1 := hsub hh
    have hnhds : Set.Ioo (0:ℝ) 1 ∈ nhds h := isOpen_Ioo.mem_nhds hmem
    exact ((hsplit.1 h hmem).differentiableAt hnhds).hasDerivAt
  have key := scalar_compact_identity053_zero ha hab hb hz hzd hderiv
  simp only [p053, alpha053, lambda053, beta053] at key
  rw [key]
  congr 1
  · refine intervalIntegral.integral_congr ?_
    intro h _
    simp only
    ring
  · ring

/-! ### 2. The two boundary limits of `beta053 0 h * (F h)^2 = (1 - h^2)/h * (F h)^2` -/

/-- **Upper boundary, from boundedness only.**  If `|F| <= C` on `Ioo rho 1` then the
boundary density `(1 - h^2)/h * (F h)^2` tends to `0` as `h -> 1` from below.  The
weight `(1 - h^2)/h` does the work: no decay of `F` is assumed. -/
theorem beta_limit_upper014 (F : ℝ → ℝ) (C ρ : ℝ)
    (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hFb : ∀ h ∈ Set.Ioo ρ 1, |F h| ≤ C) :
    Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (F h) ^ 2)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hmem : Set.Ioo ρ 1 ∈ nhdsWithin (1:ℝ) (Set.Iio 1) :=
    Ioo_mem_nhdsWithin_Iio ⟨hρ1, le_refl (1:ℝ)⟩
  refine squeeze_zero' (f := fun h : ℝ => (1 - h ^ 2) / h * (F h) ^ 2)
    (g := fun h : ℝ => (1 - h ^ 2) / ρ * C ^ 2) ?_ ?_ ?_
  · filter_upwards [hmem] with h hh
    have h0 : 0 < h := lt_trans hρ0 hh.1
    have h1 : (0:ℝ) ≤ 1 - h ^ 2 := by nlinarith [hh.2, h0]
    exact mul_nonneg (div_nonneg h1 h0.le) (sq_nonneg _)
  · filter_upwards [hmem] with h hh
    have h0 : 0 < h := lt_trans hρ0 hh.1
    have hnn : (0:ℝ) ≤ 1 - h ^ 2 := by nlinarith [hh.2, h0]
    have hsq : (F h) ^ 2 ≤ C ^ 2 := by
      have h1 : (F h) ^ 2 = |F h| ^ 2 := (sq_abs _).symm
      have h2 : |F h| ^ 2 ≤ C ^ 2 := pow_le_pow_left (abs_nonneg _) (hFb h hh) 2
      rw [h1]; exact h2
    have hdiv : (1 - h ^ 2) / h ≤ (1 - h ^ 2) / ρ :=
      div_le_div_of_nonneg_left hnn hρ0 hh.1.le
    exact mul_le_mul hdiv hsq (sq_nonneg _) (div_nonneg hnn hρ0.le)
  · have h : Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / ρ * C ^ 2)
        (nhds (1:ℝ)) (nhds ((1 - (1:ℝ) ^ 2) / ρ * C ^ 2)) := by
      apply Filter.Tendsto.mul_const
      apply Filter.Tendsto.div_const
      exact (tendsto_const_nhds.sub ((continuous_pow 2).tendsto (1:ℝ)))
    have h2 : Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / ρ * C ^ 2)
        (nhdsWithin (1:ℝ) (Set.Iio 1)) (nhds ((1 - (1:ℝ) ^ 2) / ρ * C ^ 2)) :=
      h.mono_left nhdsWithin_le_nhds
    simpa using h2

/-- **Lower boundary, from the collar.**  If `F` vanishes on `Ioo 0 δ` then the same
boundary density tends to `0` as `h -> 0` from above. -/
theorem beta_limit_lower014 (F : ℝ → ℝ) (δ : ℝ) (hδ0 : 0 < δ)
    (hFz : ∀ h ∈ Set.Ioo (0:ℝ) δ, F h = 0) :
    Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (F h) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hmem : Set.Ioo (0:ℝ) δ ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsWithin_Ioi ⟨le_refl (0:ℝ), hδ0⟩
  have hc : Filter.Tendsto (fun _ : ℝ => (0:ℝ))
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) := tendsto_const_nhds
  refine hc.congr' ?_
  filter_upwards [hmem] with h hh
  rw [hFz h hh]
  ring

/-! ### 3. The full-interval identity with bounded pole values -/

/-- **Primary consumer, Z0-PIC-Lean.**  `F` smooth on `Ioo 0 1`, vanishing on a collar
`Ioo 0 δ`, merely BOUNDED on `Ioo ρ 1`, with the three explicit integrabilities, gives

  `∫ p (F')² = ∫ p (F' - F/h)² + 2 ∫ F²`,  `p = 1 - h²`,

with true Lebesgue integrals on `Ioo 0 1`.  No pole-value decay is assumed. -/
theorem bounded_pole_identity014 (F : ℝ → ℝ) (δ C ρ : ℝ)
    (hFc : ContDiffOn ℝ (⊤ : ℕ∞) F (Set.Ioo (0:ℝ) 1))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hFz : ∀ h ∈ Set.Ioo (0:ℝ) δ, F h = 0)
    (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hFb : ∀ h ∈ Set.Ioo ρ 1, |F h| ≤ C)
    (hI1 : IntegrableOn (fun h : ℝ => (1 - h ^ 2) * (deriv F h) ^ 2)
      (Set.Ioo (0:ℝ) 1) volume)
    (hI2 : IntegrableOn (fun h : ℝ => (1 - h ^ 2) * (deriv F h - F h / h) ^ 2)
      (Set.Ioo (0:ℝ) 1) volume)
    (hI3 : IntegrableOn (fun h : ℝ => (F h) ^ 2) (Set.Ioo (0:ℝ) 1) volume) :
    (∫ h in Set.Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv F h) ^ 2)
      = (∫ h in Set.Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv F h - F h / h) ^ 2)
        + 2 * ∫ h in Set.Ioo (0:ℝ) 1, (F h) ^ 2 := by
  -- the two anchors
  have ha₀0 : (0:ℝ) < δ / 2 := by linarith
  have ha₀δ : δ / 2 < δ := by linarith
  set b₀ : ℝ := max (δ / 2) ((1 + ρ) / 2) with hb₀def
  have hb₀1 : b₀ < 1 := max_lt (by linarith) (by linarith)
  have ha₀b₀ : δ / 2 ≤ b₀ := le_max_left _ _
  have hρb₀ : ρ < b₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hb₀0 : (0:ℝ) < b₀ := lt_of_lt_of_le ha₀0 ha₀b₀
  -- the exhaustion
  set A : ℕ → ℝ := fun m => (δ / 2) / ((m : ℝ) + 1) with hAdef
  set B : ℕ → ℝ := fun m => 1 - (1 - b₀) / ((m : ℝ) + 1) with hBdef
  have hcast : ∀ m : ℕ, (1:ℝ) ≤ (m : ℝ) + 1 := by
    intro m; have : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
  have hmpos : ∀ m : ℕ, (0:ℝ) < (m : ℝ) + 1 := fun m => lt_of_lt_of_le one_pos (hcast m)
  have hA0 : ∀ m, 0 < A m := fun m => div_pos ha₀0 (hmpos m)
  have hAa₀ : ∀ m, A m ≤ δ / 2 := fun m => div_le_self ha₀0.le (hcast m)
  have hAδ : ∀ m, A m < δ := fun m => lt_of_le_of_lt (hAa₀ m) ha₀δ
  have hBb₀ : ∀ m, b₀ ≤ B m := by
    intro m
    have h : (1 - b₀) / ((m : ℝ) + 1) ≤ 1 - b₀ := div_le_self (by linarith) (hcast m)
    simp only [hBdef]; linarith
  have hB1 : ∀ m, B m < 1 := by
    intro m
    have h : 0 < (1 - b₀) / ((m : ℝ) + 1) := div_pos (by linarith) (hmpos m)
    simp only [hBdef]; linarith
  have hB0 : ∀ m, 0 < B m := fun m => lt_of_lt_of_le hb₀0 (hBb₀ m)
  have hAB : ∀ m, A m ≤ B m :=
    fun m => le_trans (le_trans (hAa₀ m) ha₀b₀) (hBb₀ m)
  have hsubIoo : ∀ m, Set.Ioc (A m) (B m) ⊆ Set.Ioo (0:ℝ) 1 := by
    intro m x hx
    exact ⟨lt_trans (hA0 m) hx.1, lt_of_le_of_lt hx.2 (hB1 m)⟩
  -- monotone divisor helper
  have hdivmono : ∀ (x : ℝ), 0 ≤ x → ∀ (m m' : ℕ), m ≤ m' →
      x / ((m' : ℝ) + 1) ≤ x / ((m : ℝ) + 1) := by
    intro x hx m m' h
    have h2 : ((m : ℝ) + 1) ≤ ((m' : ℝ) + 1) := by
      have : (m : ℝ) ≤ (m' : ℝ) := Nat.cast_le.mpr h
      linarith
    rw [div_le_div_iff (by linarith [hmpos m]) (hmpos m)]
    nlinarith
  have hmono : Monotone (fun m : ℕ => Set.Ioc (A m) (B m)) := by
    intro m m' h
    refine Set.Ioc_subset_Ioc ?_ ?_
    · exact hdivmono (δ / 2) ha₀0.le m m' h
    · simp only [hBdef]
      have := hdivmono (1 - b₀) (by linarith) m m' h
      linarith
  have hunion : (⋃ m : ℕ, Set.Ioc (A m) (B m)) = Set.Ioo (0:ℝ) 1 := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset hsubIoo
    · intro x hx
      obtain ⟨N, hN⟩ := exists_nat_gt (max ((δ / 2) / x) ((1 - b₀) / (1 - x)))
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      have hN1 : (δ / 2) / x < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      have hN2 : (1 - b₀) / (1 - x) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
      refine Set.mem_iUnion.2 ⟨N, ?_, ?_⟩
      · rw [div_lt_iff₀ (hmpos N)]
        rw [div_lt_iff₀ hx0] at hN1
        nlinarith [hN1, hx0]
      · simp only [hBdef]
        rw [div_lt_iff₀ (by linarith : (0:ℝ) < 1 - x)] at hN2
        have : (1 - b₀) / ((N : ℝ) + 1) ≤ 1 - x := by
          rw [div_le_iff₀ (hmpos N)]
          nlinarith [hN2, hx1]
        linarith
  -- convergence of the three set integrals
  have hconv : ∀ (g : ℝ → ℝ), IntegrableOn g (Set.Ioo (0:ℝ) 1) volume →
      Filter.Tendsto (fun m : ℕ => ∫ h in Set.Ioc (A m) (B m), g h) Filter.atTop
        (nhds (∫ h in Set.Ioo (0:ℝ) 1, g h)) := by
    intro g hg
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (fun m : ℕ => measurableSet_Ioc) hmono (by rw [hunion]; exact hg)
    rwa [hunion] at h
  -- the compact identity, rewritten as a set integral
  have hstep : ∀ m : ℕ,
      (∫ h in Set.Ioc (A m) (B m), (1 - h ^ 2) * (deriv F h) ^ 2)
        = (∫ h in Set.Ioc (A m) (B m),
              ((1 - h ^ 2) * (deriv F h - F h / h) ^ 2 + 2 * (F h) ^ 2))
          + (1 - (B m) ^ 2) / (B m) * (F (B m)) ^ 2 := by
    intro m
    have hid := compact_identity014 F hFc (hA0 m) (hAB m) (hB1 m)
    rw [intervalIntegral.integral_of_le (hAB m),
        intervalIntegral.integral_of_le (hAB m)] at hid
    have hzero : F (A m) = 0 := hFz (A m) ⟨hA0 m, hAδ m⟩
    rw [hid, hzero]
    ring
  -- the right boundary term tends to zero -- BOUNDEDNESS ONLY
  have hBto1 : Filter.Tendsto B Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun m : ℕ => (1 - b₀) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
      simpa using
        (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 - b₀)
    have h1 : Filter.Tendsto (fun m : ℕ => 1 - (1 - b₀) / ((m : ℝ) + 1))
        Filter.atTop (nhds ((1:ℝ) - 0)) := Filter.Tendsto.sub tendsto_const_nhds h0
    simpa [hBdef] using h1
  have hbd : Filter.Tendsto (fun m : ℕ => (1 - (B m) ^ 2) / (B m) * (F (B m)) ^ 2)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (g := fun m : ℕ => C ^ 2 / b₀ * (1 - (B m) ^ 2))
      (fun m => ?_) (fun m => ?_) ?_
    · have h1 : (0:ℝ) ≤ 1 - (B m) ^ 2 := by nlinarith [hB0 m, hB1 m]
      exact mul_nonneg (div_nonneg h1 (hB0 m).le) (sq_nonneg _)
    · -- the ONLY place where the hypothesis class differs from `full_interval_identity007`
      have hnn : (0:ℝ) ≤ 1 - (B m) ^ 2 := by nlinarith [hB0 m, hB1 m]
      have hmemρ : B m ∈ Set.Ioo ρ 1 := ⟨lt_of_lt_of_le hρb₀ (hBb₀ m), hB1 m⟩
      have habs : |F (B m)| ≤ C := hFb (B m) hmemρ
      have hsq : (F (B m)) ^ 2 ≤ C ^ 2 := by
        have h1 : (F (B m)) ^ 2 = |F (B m)| ^ 2 := (sq_abs _).symm
        have h2 : |F (B m)| ^ 2 ≤ C ^ 2 := pow_le_pow_left (abs_nonneg _) habs 2
        rw [h1]; exact h2
      have hdiv : (1 - (B m) ^ 2) / (B m) ≤ (1 - (B m) ^ 2) / b₀ :=
        div_le_div_of_nonneg_left hnn hb₀0 (hBb₀ m)
      calc (1 - (B m) ^ 2) / (B m) * (F (B m)) ^ 2
          ≤ (1 - (B m) ^ 2) / b₀ * C ^ 2 := by
            exact mul_le_mul hdiv hsq (sq_nonneg _) (div_nonneg hnn hb₀0.le)
        _ = C ^ 2 / b₀ * (1 - (B m) ^ 2) := by field_simp; ring
    · have h : Filter.Tendsto (fun m : ℕ => C ^ 2 / b₀ * (1 - (B m) ^ 2))
          Filter.atTop (nhds (C ^ 2 / b₀ * (1 - (1:ℝ) ^ 2))) :=
        ((tendsto_const_nhds.sub (hBto1.pow 2)).const_mul _)
      simpa using h
  -- pass to the limit
  have hsplit : IntegrableOn
      (fun h : ℝ => (1 - h ^ 2) * (deriv F h - F h / h) ^ 2 + 2 * (F h) ^ 2)
      (Set.Ioo (0:ℝ) 1) volume := hI2.add (hI3.const_mul 2)
  have hL := hconv _ hI1
  have hR := (hconv _ hsplit).add hbd
  rw [add_zero] at hR
  have : (∫ h in Set.Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv F h) ^ 2)
      = ∫ h in Set.Ioo (0:ℝ) 1,
          ((1 - h ^ 2) * (deriv F h - F h / h) ^ 2 + 2 * (F h) ^ 2) := by
    refine tendsto_nhds_unique hL ?_
    simpa only [hstep] using hR
  rw [this, MeasureTheory.integral_add hI2 (hI3.const_mul 2),
    MeasureTheory.integral_const_mul]

/-- The three frozen clauses as one conjunction: the identity AND both boundary limits,
under exactly the stated bounded-pole hypotheses. -/
theorem bounded_pole_package014 (F : ℝ → ℝ) (δ C ρ : ℝ)
    (hFc : ContDiffOn ℝ (⊤ : ℕ∞) F (Set.Ioo (0:ℝ) 1))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hFz : ∀ h ∈ Set.Ioo (0:ℝ) δ, F h = 0)
    (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hFb : ∀ h ∈ Set.Ioo ρ 1, |F h| ≤ C)
    (hI1 : IntegrableOn (fun h : ℝ => (1 - h ^ 2) * (deriv F h) ^ 2)
      (Set.Ioo (0:ℝ) 1) volume)
    (hI2 : IntegrableOn (fun h : ℝ => (1 - h ^ 2) * (deriv F h - F h / h) ^ 2)
      (Set.Ioo (0:ℝ) 1) volume)
    (hI3 : IntegrableOn (fun h : ℝ => (F h) ^ 2) (Set.Ioo (0:ℝ) 1) volume) :
    ((∫ h in Set.Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv F h) ^ 2)
        = (∫ h in Set.Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv F h - F h / h) ^ 2)
          + 2 * ∫ h in Set.Ioo (0:ℝ) 1, (F h) ^ 2)
      ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (F h) ^ 2)
          (nhdsWithin 1 (Set.Iio 1)) (nhds 0)
      ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (F h) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  ⟨bounded_pole_identity014 F δ C ρ hFc hδ0 hδ1 hFz hC hρ0 hρ1 hFb hI1 hI2 hI3,
   beta_limit_upper014 F C ρ hC hρ0 hρ1 hFb,
   beta_limit_lower014 F δ hδ0 hFz⟩

end KWPicone014

#check @KWPicone014.compact_identity014
#check @KWPicone014.beta_limit_upper014
#check @KWPicone014.beta_limit_lower014
#check @KWPicone014.bounded_pole_identity014
#check @KWPicone014.bounded_pole_package014

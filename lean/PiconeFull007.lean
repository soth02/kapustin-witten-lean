/-
Branch actual-picone-integral-007, owned module (B1), Stage B.

The full-interval passage: a monotone exhaustion of `Ioo 0 1` by compact
intervals `Ioc (A m) (B m)`, with the LEFT boundary term identically zero
(the pair-dependent collar) and the RIGHT boundary term squeezed to zero by
the accepted `|F| <= C * sqrt(1-h^2)` pole bound.
-/
import PiconeActual007

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory

noncomputable section

namespace KWPicone007

open KWPicone053
open KWInteger084
open KWData086
open KWHigh093
open KWIntegrability004

/-- **Generic full-interval Picone identity.**  Assumes only: smoothness on the
open interval, a collar `F = 0` on `Ioo 0 δ`, the pole bound
`|F| ≤ C * sqrt (1-h^2)` on `Ioo ρ 1`, and the three integrability facts.
No endpoint value, no derivative premise and no `ClassT` hypothesis survives. -/
theorem full_interval_identity007 (F : ℝ → ℝ) (δ C ρ : ℝ)
    (hFc : ContDiffOn ℝ (⊤ : ℕ∞) F (Set.Ioo (0:ℝ) 1))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hFz : ∀ h ∈ Set.Ioo (0:ℝ) δ, F h = 0)
    (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hFb : ∀ h ∈ Set.Ioo ρ 1, |F h| ≤ C * s093 h)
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
    have hid := compact_identity007 F hFc (hA0 m) (hAB m) (hB1 m)
    rw [intervalIntegral.integral_of_le (hAB m),
        intervalIntegral.integral_of_le (hAB m)] at hid
    have hzero : F (A m) = 0 := hFz (A m) ⟨hA0 m, hAδ m⟩
    rw [hid, hzero]
    ring
  -- the right boundary term tends to zero
  have hBto1 : Filter.Tendsto B Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun m : ℕ => (1 - b₀) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
      simpa using
        (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 - b₀)
    have h1 : Filter.Tendsto (fun m : ℕ => 1 - (1 - b₀) / ((m : ℝ) + 1))
        Filter.atTop (nhds ((1:ℝ) - 0)) := Filter.Tendsto.sub tendsto_const_nhds h0
    simpa [hBdef] using h1
  have hbd : Filter.Tendsto (fun m : ℕ => (1 - (B m) ^ 2) / (B m) * (F (B m)) ^ 2)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (g := fun m : ℕ => C ^ 2 / b₀ * (1 - (B m) ^ 2) ^ 2)
      (fun m => ?_) (fun m => ?_) ?_
    · have h1 : (0:ℝ) ≤ 1 - (B m) ^ 2 := by nlinarith [hB0 m, hB1 m]
      exact mul_nonneg (div_nonneg h1 (hB0 m).le) (sq_nonneg _)
    · -- bound by (C^2 / b₀) * (1 - B m ^ 2) ^ 2
      have hnn : (0:ℝ) ≤ 1 - (B m) ^ 2 := by nlinarith [hB0 m, hB1 m]
      have hmemρ : B m ∈ Set.Ioo ρ 1 := ⟨lt_of_lt_of_le hρb₀ (hBb₀ m), hB1 m⟩
      have habs : |F (B m)| ≤ C * s093 (B m) := hFb (B m) hmemρ
      have hsq : (F (B m)) ^ 2 ≤ C ^ 2 * (1 - (B m) ^ 2) := by
        have h1 : (F (B m)) ^ 2 = |F (B m)| ^ 2 := (sq_abs _).symm
        have h2 : |F (B m)| ^ 2 ≤ (C * s093 (B m)) ^ 2 :=
          pow_le_pow_left (abs_nonneg _) habs 2
        have h3 : (C * s093 (B m)) ^ 2 = C ^ 2 * (1 - (B m) ^ 2) := by
          have : s093 (B m) ^ 2 = 1 - (B m) ^ 2 := by
            show Real.sqrt (1 - (B m) ^ 2) ^ 2 = 1 - (B m) ^ 2
            exact Real.sq_sqrt hnn
          rw [mul_pow, this]
        rw [h1]; rw [h3] at h2; exact h2
      have hBpos : 0 < B m := hB0 m
      have hdiv : (1 - (B m) ^ 2) / (B m) ≤ (1 - (B m) ^ 2) / b₀ := by
        apply div_le_div_of_nonneg_left hnn hb₀0 (hBb₀ m)
      calc (1 - (B m) ^ 2) / (B m) * (F (B m)) ^ 2
          ≤ (1 - (B m) ^ 2) / b₀ * (C ^ 2 * (1 - (B m) ^ 2)) := by
            apply mul_le_mul hdiv hsq (by positivity) (by positivity)
        _ = C ^ 2 / b₀ * (1 - (B m) ^ 2) ^ 2 := by field_simp; ring
    · have h : Filter.Tendsto (fun m : ℕ => C ^ 2 / b₀ * (1 - (B m) ^ 2) ^ 2)
          Filter.atTop (nhds (C ^ 2 / b₀ * (1 - (1:ℝ) ^ 2) ^ 2)) := by
        exact (((tendsto_const_nhds.sub (hBto1.pow 2)).pow 2).const_mul _)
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

end KWPicone007

#check @KWPicone007.full_interval_identity007

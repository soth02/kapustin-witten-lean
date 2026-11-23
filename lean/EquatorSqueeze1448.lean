import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Input2EquatorSqueeze434

theorem equator_part_tendsto_zero {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : ℝ → F →L[ℝ] F) (v : ℝ → F) (e : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) {L K : ℝ}
    (hK : 0 ≤ K) (hv : ContinuousOn v (Set.Ioo 0 1))
    (hA : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ‖A b‖ ≤ K * Real.sqrt (1 - b ^ 2))
    (hε0 : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (he0 : ∀ᶠ n in atTop, ∀ b : ℝ, b ∉ Set.Ioo (ε n / 2) (ε n) → e n b = 0)
    (heb : ∀ᶠ n in atTop, ∀ b : ℝ, |e n b| ≤ L / ε n)
    (hshell : Tendsto (fun η : ℝ => η⁻¹ * (∫ s in (η / 2)..η, ‖v s‖ ^ 2)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun n => ∫ t, ((e n t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ) atTop (𝓝 0) := by
  -- (4) the scales tend to zero from the right, so the shell averages along `ε n` tend to zero
  have hεw : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε hεlim (Eventually.of_forall hε0)
  have hS := (hshell.comp hεw).const_mul (L * K)
  rw [mul_zero] at hS
  refine squeeze_zero_norm' ?_ hS
  -- (1) eventually `ε n < 1`, and the support and size clauses hold
  have hlt1 : ∀ᶠ n in atTop, ε n < 1 := hεlim.eventually (eventually_lt_nhds one_pos)
  filter_upwards [he0, heb, hlt1] with n hen hbn hn1
  have hεn := hε0 n
  have hL : 0 ≤ L / ε n := (abs_nonneg _).trans (hbn 0)
  have hsub : Set.Icc (ε n / 2) (ε n) ⊆ Set.Ioo 0 1 := fun t ht =>
    ⟨lt_of_lt_of_le (half_pos hεn) ht.1, lt_of_le_of_lt ht.2 hn1⟩
  -- the dominating function: `(L / ε n * K) ‖v‖²` on the half shell, zero elsewhere
  set g : ℝ → ℝ := Set.indicator (Set.Ioo (ε n / 2) (ε n))
    (fun t => (L / ε n * K) * ‖v t‖ ^ 2) with hg
  -- (2) pointwise domination
  have hpt : ∀ t, ‖((e n t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ‖ ≤ g t := by
    intro t
    by_cases ht : t ∈ Set.Ioo (ε n / 2) (ε n)
    · rw [hg, Set.indicator_of_mem ht]
      have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := hsub (Set.Ioo_subset_Icc_self ht)
      have hAK : ‖A t‖ ≤ K := by
        have h1 : Real.sqrt (1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg t])
        calc ‖A t‖ ≤ K * Real.sqrt (1 - t ^ 2) := hA t ht01
          _ ≤ K * 1 := mul_le_mul_of_nonneg_left h1 hK
          _ = K := mul_one K
      have hin : ‖⟪v t, A t (v t)⟫_ℂ‖ ≤ ‖v t‖ * (K * ‖v t‖) := by
        calc ‖⟪v t, A t (v t)⟫_ℂ‖ ≤ ‖v t‖ * ‖A t (v t)‖ := norm_inner_le_norm _ _
          _ ≤ ‖v t‖ * (‖A t‖ * ‖v t‖) :=
              mul_le_mul_of_nonneg_left ((A t).le_opNorm (v t)) (norm_nonneg _)
          _ ≤ ‖v t‖ * (K * ‖v t‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAK (norm_nonneg _))
                (norm_nonneg _)
      calc ‖((e n t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ‖
          = |e n t| * ‖⟪v t, A t (v t)⟫_ℂ‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (L / ε n) * (‖v t‖ * (K * ‖v t‖)) := mul_le_mul (hbn t) hin (norm_nonneg _) hL
        _ = (L / ε n * K) * ‖v t‖ ^ 2 := by ring
    · rw [hg, Set.indicator_of_not_mem ht, hen t ht]
      simp
  -- (3) integrability of the dominating function: `v` is continuous on the closed half shell
  have hcont : ContinuousOn (fun t => (L / ε n * K) * ‖v t‖ ^ 2) (Set.Icc (ε n / 2) (ε n)) :=
    continuousOn_const.mul (((hv.mono hsub).norm).pow 2)
  have hgi : Integrable g := by
    rw [hg, integrable_indicator_iff measurableSet_Ioo]
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  -- the integral of the dominating function is `L * K` times the shell average
  have hgint : ∫ t, g t = L * K * ((ε n)⁻¹ * ∫ s in (ε n / 2)..(ε n), ‖v s‖ ^ 2) := by
    rw [hg, integral_indicator measurableSet_Ioo, integral_const_mul,
      intervalIntegral.integral_of_le (half_le_self hεn.le), integral_Ioc_eq_integral_Ioo]
    ring
  calc ‖∫ t, ((e n t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ‖ ≤ ∫ t, g t :=
        norm_integral_le_of_norm_le hgi (ae_of_all _ hpt)
    _ = L * K * ((fun η : ℝ => η⁻¹ * (∫ s in (η / 2)..η, ‖v s‖ ^ 2)) ∘ ε) n := by
        rw [hgint]; rfl

end Input2EquatorSqueeze434

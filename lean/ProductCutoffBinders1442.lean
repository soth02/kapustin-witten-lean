import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Support
import Mathlib.Order.Filter.AtTopBot.Basic

set_option autoImplicit false

open Filter

namespace Input2ProductCutoff428

theorem product_cutoff_binders (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψ0 : ∀ x ≤ (1 / 2 : ℝ), ψ x = 0) (hψ1 : ∀ x : ℝ, 1 ≤ x → ψ x = 1)
    (hψnn : ∀ x, 0 ≤ ψ x)
    (ε R : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hR : ∀ n, 0 < R n)
    (hεlim : Tendsto ε atTop (nhds 0)) (hRlim : Tendsto R atTop (nhds 0))
    (χ : ℕ → ℝ → ℝ) (hχdef : ∀ n b, χ n b = ψ (b / ε n) * ψ ((1 - b ^ 2) / R n ^ 2)) :
    (∀ n, ContDiff ℝ 1 (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n, tsupport (χ n) ⊆ Set.Ioo 0 1) ∧ (∀ n t, 0 ≤ χ n t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n => χ n t) atTop (nhds 1)) := by
  have hc : ∀ n, χ n = fun b => ψ (b / ε n) * ψ ((1 - b ^ 2) / R n ^ 2) :=
    fun n => funext (hχdef n)
  have hs : ∀ n, tsupport (χ n) ⊆ {b : ℝ | ε n / 2 ≤ b ∧ b ^ 2 ≤ 1 - R n ^ 2 / 2} := by
    intro n
    apply closure_minimal
    · intro b hb
      have hn : χ n b ≠ 0 := hb
      have hleft : 1 / 2 < b / ε n := by
        by_contra h
        exact hn (by rw [hχdef, hψ0 _ (le_of_not_gt h), zero_mul])
      have hright : 1 / 2 < (1 - b ^ 2) / R n ^ 2 := by
        by_contra h
        exact hn (by rw [hχdef, hψ0 _ (le_of_not_gt h), mul_zero])
      have hl := (lt_div_iff₀ (hε n)).mp hleft
      have hr := (lt_div_iff₀ (sq_pos_of_pos (hR n))).mp hright
      constructor <;> nlinarith
    · exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_le (continuous_id.pow 2) continuous_const)
  have hsi : ∀ n, tsupport (χ n) ⊆ Set.Ioo 0 1 := by
    intro n b hb
    obtain ⟨hl, hr⟩ := hs n hb
    have hp := hε n
    have hq := sq_pos_of_pos (hR n)
    constructor <;> nlinarith
  refine ⟨?_, ?_, hsi, ?_, ?_⟩
  · intro n
    rw [hc n]
    exact (hψ.comp (contDiff_id.div_const _)).mul
      (hψ.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))
  · intro n
    exact isCompact_Icc.of_isClosed_subset isClosed_closure
      (fun b hb => ⟨(hsi n hb).1.le, (hsi n hb).2.le⟩)
  · intro n t
    rw [hχdef]
    exact mul_nonneg (hψnn _) (hψnn _)
  · intro t ht
    have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have he := hεlim.eventually_lt_const ht.1
    have hRsq : Tendsto (fun n => R n ^ 2) atTop (nhds 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using hRlim.pow 2
    have hr := hRsq.eventually_lt_const ht2
    apply tendsto_const_nhds.congr'
    filter_upwards [he, hr] with n hn hm
    rw [hχdef, hψ1 _ ((one_le_div (hε n)).2 hn.le),
      hψ1 _ ((one_le_div (sq_pos_of_pos (hR n))).2 hm.le), mul_one]


end Input2ProductCutoff428

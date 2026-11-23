import Input2AngularCoreSubmodule336
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946
open scoped ContDiff

namespace Input2SeparatedTest433

theorem separated_test_admissible (ξ τ : ℝ → ℝ) (G : Euc3 → CValue) {δ : ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hξs : tsupport ξ ⊆ Set.Ioo 0 1)
    (hδ : 0 < δ) (hδξ : ∀ b ∈ tsupport ξ, δ ≤ 1 - b ^ 2)
    (hτ : ContDiff ℝ ∞ τ) (hτ0 : ∀ s : ℝ, s ≤ δ / 2 → τ s = 0)
    (hτ1 : ∀ s : ℝ, δ ≤ s → τ s = 1)
    (hG : ContDiffOn ℝ ∞ G {x : Euc3 | 0 < x 0 ^ 2 + x 1 ^ 2}) :
    (ContDiff ℝ ∞ (fun x : Euc3 => (τ (x 0 ^ 2 + x 1 ^ 2) * ξ (x 2)) • G x) ∧
      tsupport (fun n : Sphere3 =>
          (fun x : Euc3 => (τ (x 0 ^ 2 + x 1 ^ 2) * ξ (x 2)) • G x) (n : Euc3)) ⊆
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) ∧
    ∀ n : Sphere3,
      (τ ((n : Euc3) 0 ^ 2 + (n : Euc3) 1 ^ 2) * ξ ((n : Euc3) 2)) • G (n : Euc3) =
        ξ ((n : Euc3) 2) • G (n : Euc3) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun x : Euc3 => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff
  have hp : ContDiff ℝ ∞ (fun x : Euc3 => x 0 ^ 2 + x 1 ^ 2) :=
    ((hc 0).pow 2).add ((hc 1).pow 2)
  have hs : ContDiff ℝ ∞ (fun x : Euc3 => τ (x 0 ^ 2 + x 1 ^ 2) * ξ (x 2)) :=
    (hτ.comp hp).mul (hξ.comp (hc 2))
  have hsm : ContDiff ℝ ∞ (fun x : Euc3 => (τ (x 0 ^ 2 + x 1 ^ 2) * ξ (x 2)) • G x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : 0 < x 0 ^ 2 + x 1 ^ 2
    · exact hs.contDiffAt.smul (hG.contDiffAt ((isOpen_lt continuous_const hp.continuous).mem_nhds hx))
    · have hz : x 0 ^ 2 + x 1 ^ 2 < δ / 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have he := hp.continuous.continuousAt.eventually (gt_mem_nhds hz)
      apply (contDiffAt_const (c := (0 : CValue))).congr_of_eventuallyEq
      filter_upwards [he] with y hy
      simp [hτ0 _ (le_of_lt hy)]
  have hsupp : tsupport (fun n : Sphere3 =>
      (τ ((n : Euc3) 0 ^ 2 + (n : Euc3) 1 ^ 2) * ξ ((n : Euc3) 2)) • G (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)} := by
    have hcl : IsClosed {n : Sphere3 | (n : Euc3) 2 ∈ tsupport ξ} :=
      (isClosed_tsupport ξ).preimage ((hc 2).continuous.comp continuous_subtype_val)
    have hsub : Function.support (fun n : Sphere3 =>
        (τ ((n : Euc3) 0 ^ 2 + (n : Euc3) 1 ^ 2) * ξ ((n : Euc3) 2)) • G (n : Euc3)) ⊆
        {n : Sphere3 | (n : Euc3) 2 ∈ tsupport ξ} := by
      intro n hn
      apply subset_tsupport ξ
      intro hz
      exact hn (by simp [hz])
    exact (closure_minimal hsub hcl).trans (fun n hn => (hξs hn).1)
  refine ⟨⟨hsm, hsupp⟩, ?_⟩
  intro n
  by_cases hz : ξ ((n : Euc3) 2) = 0
  · simp [hz]
  · have hb := hδξ _ (subset_tsupport ξ hz)
    have hn := n.property
    have heq : (n : Euc3) 0 ^ 2 + (n : Euc3) 1 ^ 2 + (n : Euc3) 2 ^ 2 = 1 := by
      change (n : Euc3) ∈ Metric.sphere (0 : Euc3) 1 at hn
      rw [EuclideanSpace.sphere_zero_eq 1 (by norm_num)] at hn
      simpa [Fin.sum_univ_three] using hn
    rw [hτ1 _ (by linarith), one_mul]


end Input2SeparatedTest433

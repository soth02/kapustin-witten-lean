import GmOffDiagOverlap159
import Mathlib.Analysis.NormedSpace.FunctionSeries
open scoped BigOperators
open GmOffDiagOverlap159
set_option autoImplicit false
namespace GmParamFourier251

theorem continuousOn_iterate_diff251 {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] (S : Set P) (b : P → (Fin 3 → ℤ) → E)
    (hb : ∀ n : Fin 3 → ℤ, ContinuousOn (fun p : P => b p n) S) (j : Fin 3) :
    ∀ (k : ℕ) (n : Fin 3 → ℤ),
      ContinuousOn (fun p : P => Nat.iterate (diff j) k (b p) n) S := by
  intro k
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    intro n
    simpa only [Function.iterate_succ_apply', diff] using (ih (n + ej j)).sub (ih n)

theorem continuous_ephase251 (n : Fin 3 → ℤ) : Continuous (fun r => ephase r n) := by
  unfold ephase
  fun_prop

theorem norm_ephase251 (r : Fin 3 → ℝ) (n : Fin 3 → ℤ) : ‖ephase r n‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_dj251 (i : Fin 3) : Continuous (dj i) := by
  unfold dj
  fun_prop

theorem continuousOn_F216_param251 {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (S : Set P) (c : P → (Fin 3 → ℤ) → E) (u : (Fin 3 → ℤ) → ℝ)
    (hc : ∀ n : Fin 3 → ℤ, ContinuousOn (fun p : P => c p n) S)
    (hu : Summable u) (hcu : ∀ p ∈ S, ∀ n : Fin 3 → ℤ, ‖c p n‖ ≤ u n) :
    ContinuousOn (fun q : P × (Fin 3 → ℝ) => F216 (c q.1) q.2) (S ×ˢ Set.univ) := by
  have hm (n : Fin 3 → ℤ) : ContinuousOn
      (fun q : P × (Fin 3 → ℝ) => ephase q.2 n • c q.1 n) (S ×ˢ Set.univ) :=
    ((continuous_ephase251 n).comp continuous_snd).continuousOn.smul
      ((hc n).comp continuous_fst.continuousOn (fun _ h => h.1))
  have hs := continuousOn_tsum hm hu (fun n q hq => by
    simpa only [norm_smul, norm_ephase251, one_mul] using hcu q.1 hq.1 n)
  exact continuousOn_const.smul hs

theorem continuousOn_divided_param251 {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (S : Set P) (a : P → (Fin 3 → ℤ) → E) (i : Fin 3) (u : (Fin 3 → ℤ) → ℝ)
    (ha : ∀ n : Fin 3 → ℤ, ContinuousOn (fun p : P => a p n) S)
    (hu : Summable u)
    (hau : ∀ p ∈ S, ∀ n : Fin 3 → ℤ, ‖Nat.iterate (diff i) 6 (a p) n‖ ≤ u n) :
    ContinuousOn
      (fun q : P × (Fin 3 → ℝ) =>
        (dj i q.2 ^ 6)⁻¹ • F216 (Nat.iterate (diff i) 6 (a q.1)) q.2)
      (S ×ˢ {r : Fin 3 → ℝ | dj i r ≠ 0}) := by
  have hF := continuousOn_F216_param251 S
    (fun p => Nat.iterate (diff i) 6 (a p)) u
    (continuousOn_iterate_diff251 S a ha i 6) hu hau
  have hd : ContinuousOn (fun q : P × (Fin 3 → ℝ) => (dj i q.2 ^ 6)⁻¹)
      (S ×ˢ {r : Fin 3 → ℝ | dj i r ≠ 0}) :=
    (((continuous_dj251 i).comp continuous_snd).pow 6).continuousOn.inv₀
      (fun q hq => pow_ne_zero _ hq.2)
  exact hd.smul (hF.mono (fun _ h => ⟨h.1, Set.mem_univ _⟩))
end GmParamFourier251

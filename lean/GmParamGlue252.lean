import GmOffDiagOverlap159
import GmParamFourier251
open scoped BigOperators
open GmOffDiagOverlap159
open Classical
set_option autoImplicit false
namespace GmParamGlue252
theorem param_glue252 {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (S : Set P) (a : P → (Fin 3 → ℤ) → E) (u : (Fin 3 → ℤ) → ℝ)
    (g : P → (Fin 3 → ℝ) → E)
    (hcont : ∀ (j : Fin 3) (n : Fin 3 → ℤ),
      ContinuousOn (fun p : P => Nat.iterate (diff j) 6 (a p) n) S)
    (hu : Summable u)
    (hall : ∀ p ∈ S, ∀ (j : Fin 3) (n : Fin 3 → ℤ),
      ‖Nat.iterate (diff j) 6 (a p) n‖ ≤ u n) :
    let Q : Fin 3 → P → (Fin 3 → ℝ) → E := fun i p r =>
      (dj i r ^ 6)⁻¹ • F216 (Nat.iterate (diff i) 6 (a p)) r
    let G : P × (Fin 3 → ℝ) → E := fun q =>
      if dj 0 q.2 ≠ 0 then Q 0 q.1 q.2
      else if dj 1 q.2 ≠ 0 then Q 1 q.1 q.2
      else if dj 2 q.2 ≠ 0 then Q 2 q.1 q.2
      else g q.1 q.2
    (∀ p ∈ S, ∀ (i : Fin 3) (r : Fin 3 → ℝ), dj i r ≠ 0 → G (p, r) = Q i p r) ∧
      ContinuousOn G (S ×ˢ {r : Fin 3 → ℝ | ∃ i : Fin 3, dj i r ≠ 0}) := by
  dsimp only
  let Q : Fin 3 → P → (Fin 3 → ℝ) → E := fun i p r =>
    (dj i r ^ 6)⁻¹ • F216 (Nat.iterate (diff i) 6 (a p)) r
  let G : P × (Fin 3 → ℝ) → E := fun q =>
    if dj 0 q.2 ≠ 0 then Q 0 q.1 q.2
    else if dj 1 q.2 ≠ 0 then Q 1 q.1 q.2
    else if dj 2 q.2 ≠ 0 then Q 2 q.1 q.2 else g q.1 q.2
  change (∀ p ∈ S, ∀ i r, dj i r ≠ 0 → G (p,r) = Q i p r) ∧ _
  have hs (p : P) (hp : p ∈ S) (i : Fin 3) (r : Fin 3 → ℝ) :
      Summable (fun n => ephase r n • Nat.iterate (diff i) 6 (a p) n) := by
    apply Summable.of_norm_bounded u hu
    intro n
    simpa only [norm_smul, GmParamFourier251.norm_ephase251, one_mul] using hall p hp i n
  have hpair (p : P) (hp : p ∈ S) (i j : Fin 3) (r : Fin 3 → ℝ)
      (hi : dj i r ≠ 0) (hj : dj j r ≠ 0) : Q i p r = Q j p r :=
    (overlap159 (a p) i j r (hs p hp i r) (hs p hp j r)).2 hi hj
  have heq : ∀ p ∈ S, ∀ i r, dj i r ≠ 0 → G (p,r) = Q i p r := by
    intro p hp i r hi
    dsimp only [G]
    split_ifs with h0 h1 h2
    · exact hpair p hp 0 i r h0 hi
    · exact hpair p hp 1 i r h1 hi
    · exact hpair p hp 2 i r h2 hi
    · fin_cases i <;> contradiction
  refine ⟨heq, ?_⟩
  have hQ (i : Fin 3) : ContinuousOn (fun q : P × (Fin 3 → ℝ) => Q i q.1 q.2)
      (S ×ˢ {r : Fin 3 → ℝ | dj i r ≠ 0}) := by
    have hF := GmParamFourier251.continuousOn_F216_param251 S
      (fun p => Nat.iterate (diff i) 6 (a p)) u (hcont i) hu (fun p hp n => hall p hp i n)
    have hd : ContinuousOn (fun q : P × (Fin 3 → ℝ) => (dj i q.2 ^ 6)⁻¹)
        (S ×ˢ {r : Fin 3 → ℝ | dj i r ≠ 0}) :=
      (((GmParamFourier251.continuous_dj251 i).comp continuous_snd).pow 6).continuousOn.inv₀
        (fun q hq => pow_ne_zero _ hq.2)
    exact hd.smul (hF.mono (fun _ h => ⟨h.1, Set.mem_univ _⟩))
  apply continuousOn_of_locally_continuousOn
  intro q hq
  obtain ⟨i, hi⟩ := hq.2
  let T : Set (P × (Fin 3 → ℝ)) := {q | dj i q.2 ≠ 0}
  have hT : IsOpen T := isOpen_ne.preimage
    ((GmParamFourier251.continuous_dj251 i).comp continuous_snd)
  refine ⟨T, hT, hi, ?_⟩
  apply (hQ i |>.mono (fun x hx => ⟨hx.1.1, hx.2⟩)).congr
  intro x hx
  exact heq x.1 hx.1.1 i x.2 hx.2

end GmParamGlue252

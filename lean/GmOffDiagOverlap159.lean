import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.Algebra.InfiniteSum.Module
set_option autoImplicit false
open scoped BigOperators

/-!
# Sixth-difference shift and overlap identities (planner unit gm/162/U159O, OL-L)

Lean port of the accepted Written OL-W argument (gm-offdiagrh-1211-dd9fcb, PROOF.md §§1–2).
The five exported definitions carry exactly the local-let bodies of the planner skeleton.
No summability of the original coefficient sequence is assumed anywhere.
-/

namespace GmOffDiagOverlap159

/-- Lattice unit vector `e_j` in `ℤ^3`. -/
noncomputable def ej : Fin 3 → (Fin 3 → ℤ) := fun j => Pi.single j (1 : ℤ)

/-- Forward difference in direction `j`: `(diff j b) n = b (n + e_j) - b n`. -/
noncomputable def diff {E : Type*} [AddCommGroup E] :
    Fin 3 → ((Fin 3 → ℤ) → E) → ((Fin 3 → ℤ) → E) :=
  fun j b n => b (n + ej j) - b n

/-- Positive reconstruction phase `exp(i π n·r / 3)`. -/
noncomputable def ephase : (Fin 3 → ℝ) → (Fin 3 → ℤ) → ℂ :=
  fun r n => Complex.exp
    (((Real.pi / 3 * ∑ l : Fin 3, (n l : ℝ) * r l : ℝ) : ℂ) * Complex.I)

/-- Normalized lattice Fourier series `216⁻¹ ∑ₙ exp(i π n·r/3) b(n)`. -/
noncomputable def F216 {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :
    ((Fin 3 → ℤ) → E) → (Fin 3 → ℝ) → E :=
  fun b r => (1 / 216 : ℂ) • ∑' n : Fin 3 → ℤ, ephase r n • b n

/-- Negative difference phase `exp(-i π r_j/3) - 1`. -/
noncomputable def dj : Fin 3 → (Fin 3 → ℝ) → ℂ :=
  fun j r => Complex.exp (-(((Real.pi / 3 * r j : ℝ) : ℂ)) * Complex.I) - 1

/-- The finite dot product shifts by `r_j` under `n ↦ n + e_j`. -/
theorem dot_shift159 (n : Fin 3 → ℤ) (j : Fin 3) (r : Fin 3 → ℝ) :
    ∑ l : Fin 3, (((n + ej j) l : ℤ) : ℝ) * r l = ∑ l : Fin 3, (n l : ℝ) * r l + r j := by
  first
    | (simp [ej, Pi.single_apply, add_mul, Finset.sum_add_distrib]; done)
    | (fin_cases j <;> simp [ej, Fin.sum_univ_three] <;> ring)

/-- Phase shift: `phase(n) = exp(-i π r_j/3) · phase(n + e_j)`. -/
theorem ephase_shift159 (r : Fin 3 → ℝ) (n : Fin 3 → ℤ) (j : Fin 3) :
    ephase r n =
      Complex.exp (-(((Real.pi / 3 * r j : ℝ) : ℂ)) * Complex.I) * ephase r (n + ej j) := by
  simp only [ephase]
  rw [← Complex.exp_add, dot_shift159]
  congr 1
  push_cast
  ring

section generic

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E] [T2Space E]

/-- Phased summability of `b` gives phased summability of the shift `n ↦ b (n + e_j)`,
and the shifted phased series is the negative phase times the original one. -/
theorem shift_summable_tsum159 (b : (Fin 3 → ℤ) → E) (j : Fin 3) (r : Fin 3 → ℝ)
    (hb : Summable (fun n => ephase r n • b n)) :
    Summable (fun n => ephase r n • b (n + ej j)) ∧
      ∑' n, ephase r n • b (n + ej j) =
        Complex.exp (-(((Real.pi / 3 * r j : ℝ) : ℂ)) * Complex.I) •
          ∑' n, ephase r n • b n := by
  have hre : Summable (fun n => ephase r (n + ej j) • b (n + ej j)) := by
    have h := (Equiv.addRight (ej j)).summable_iff.mpr hb
    exact h
  have hfun : (fun n => ephase r n • b (n + ej j)) =
      (fun n => Complex.exp (-(((Real.pi / 3 * r j : ℝ) : ℂ)) * Complex.I) •
        (ephase r (n + ej j) • b (n + ej j))) := by
    funext n
    rw [ephase_shift159 r n j, smul_smul]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hre.const_smul _
  · rw [hfun, Summable.tsum_const_smul _ hre]
    congr 1
    exact (Equiv.addRight (ej j)).tsum_eq (fun n => ephase r n • b n)

/-- One step: phased summability is preserved by `diff j`, and
`F216 (diff j b) r = dj j r • F216 b r`. -/
theorem one_step159 (b : (Fin 3 → ℤ) → E) (j : Fin 3) (r : Fin 3 → ℝ)
    (hb : Summable (fun n => ephase r n • b n)) :
    Summable (fun n => ephase r n • diff j b n) ∧
      F216 (diff j b) r = dj j r • F216 b r := by
  obtain ⟨hs, ht⟩ := shift_summable_tsum159 b j r hb
  have hfun : (fun n => ephase r n • diff j b n) =
      (fun n => ephase r n • b (n + ej j) - ephase r n • b n) := by
    funext n
    simp only [diff, smul_sub]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hs.sub hb
  · show (1 / 216 : ℂ) • ∑' n : Fin 3 → ℤ, ephase r n • diff j b n =
      (Complex.exp (-(((Real.pi / 3 * r j : ℝ) : ℂ)) * Complex.I) - 1) •
        ((1 / 216 : ℂ) • ∑' n : Fin 3 → ℤ, ephase r n • b n)
    rw [hfun, Summable.tsum_sub hs hb, ht, smul_sub, sub_smul, one_smul, smul_smul, smul_smul,
      mul_comm (1 / 216 : ℂ)]

/-- Iterated shift identity with the phased-summability invariant. -/
theorem iter_step159 (j : Fin 3) (r : Fin 3 → ℝ) :
    ∀ (k : ℕ) (b : (Fin 3 → ℤ) → E), Summable (fun n => ephase r n • b n) →
      Summable (fun n => ephase r n • Nat.iterate (diff j) k b n) ∧
        F216 (Nat.iterate (diff j) k b) r = dj j r ^ k • F216 b r := by
  intro k
  induction k with
  | zero =>
    intro b hb
    exact ⟨hb, by simp⟩
  | succ k ih =>
    intro b hb
    obtain ⟨hs, ht⟩ := ih b hb
    obtain ⟨hs', ht'⟩ := one_step159 (Nat.iterate (diff j) k b) j r hs
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact hs'
    · rw [Function.iterate_succ_apply', ht', ht, smul_smul, pow_succ']

/-- Coordinate differences commute. -/
theorem diff_commute159 (i j : Fin 3) :
    Function.Commute (diff (E := E) i) (diff (E := E) j) := by
  intro b
  funext n
  have h : n + ej j + ej i = n + ej i + ej j := add_right_comm _ _ _
  simp only [diff, h]
  abel

/-- Overlap identity and divided overlap agreement. -/
theorem overlap159 (a : (Fin 3 → ℤ) → E) (i j : Fin 3) (r : Fin 3 → ℝ)
    (hi : Summable (fun n => ephase r n • Nat.iterate (diff i) 6 a n))
    (hj : Summable (fun n => ephase r n • Nat.iterate (diff j) 6 a n)) :
    (dj j r ^ 6 • F216 (Nat.iterate (diff i) 6 a) r =
        dj i r ^ 6 • F216 (Nat.iterate (diff j) 6 a) r) ∧
      (dj i r ≠ 0 → dj j r ≠ 0 →
        (dj i r ^ 6)⁻¹ • F216 (Nat.iterate (diff i) 6 a) r =
          (dj j r ^ 6)⁻¹ • F216 (Nat.iterate (diff j) 6 a) r) := by
  have h1 := (iter_step159 j r 6 (Nat.iterate (diff i) 6 a) hi).2
  have h2 := (iter_step159 i r 6 (Nat.iterate (diff j) 6 a) hj).2
  have hc : Nat.iterate (diff j) 6 (Nat.iterate (diff i) 6 a) =
      Nat.iterate (diff i) 6 (Nat.iterate (diff j) 6 a) :=
    ((diff_commute159 (E := E) i j).iterate_iterate 6 6 a).symm
  have heq : dj j r ^ 6 • F216 (Nat.iterate (diff i) 6 a) r =
      dj i r ^ 6 • F216 (Nat.iterate (diff j) 6 a) r := by
    rw [← h1, ← h2, hc]
  refine ⟨heq, ?_⟩
  intro hi0 hj0
  have hp : dj i r ^ 6 ≠ 0 := pow_ne_zero 6 hi0
  have hq : dj j r ^ 6 ≠ 0 := pow_ne_zero 6 hj0
  calc (dj i r ^ 6)⁻¹ • F216 (Nat.iterate (diff i) 6 a) r
      = ((dj i r ^ 6)⁻¹ * (dj j r ^ 6)⁻¹) •
          (dj j r ^ 6 • F216 (Nat.iterate (diff i) 6 a) r) := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hq, mul_one]
    _ = ((dj i r ^ 6)⁻¹ * (dj j r ^ 6)⁻¹) •
          (dj i r ^ 6 • F216 (Nat.iterate (diff j) 6 a) r) := by
        rw [heq]
    _ = (dj j r ^ 6)⁻¹ • F216 (Nat.iterate (diff j) 6 a) r := by
        rw [smul_smul, mul_comm (dj i r ^ 6)⁻¹, mul_assoc, inv_mul_cancel₀ hp, mul_one]

end generic

theorem sixth_difference_overlap159
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E] [T2Space E] :
    let ej : Fin 3 → (Fin 3 → ℤ) := fun j => Pi.single j (1 : ℤ)
    let diff : Fin 3 → ((Fin 3 → ℤ) → E) → ((Fin 3 → ℤ) → E) :=
      fun j b n => b (n + ej j) - b n
    let ephase : (Fin 3 → ℝ) → (Fin 3 → ℤ) → ℂ :=
      fun r n => Complex.exp
        (((Real.pi / 3 * ∑ l : Fin 3, (n l : ℝ) * r l : ℝ) : ℂ) * Complex.I)
    let F216 : ((Fin 3 → ℤ) → E) → (Fin 3 → ℝ) → E :=
      fun b r => (1 / 216 : ℂ) • ∑' n : Fin 3 → ℤ, ephase r n • b n
    let dj : Fin 3 → (Fin 3 → ℝ) → ℂ :=
      fun j r => Complex.exp (-(((Real.pi / 3 * r j : ℝ) : ℂ)) * Complex.I) - 1
    (∀ (b : (Fin 3 → ℤ) → E) (j : Fin 3) (r : Fin 3 → ℝ),
      Summable (fun n => ephase r n • b n) →
      F216 (Nat.iterate (diff j) 6 b) r = dj j r ^ 6 • F216 b r) ∧
    (∀ (a : (Fin 3 → ℤ) → E) (i j : Fin 3) (r : Fin 3 → ℝ),
      Summable (fun n => ephase r n • Nat.iterate (diff i) 6 a n) →
      Summable (fun n => ephase r n • Nat.iterate (diff j) 6 a n) →
      (dj j r ^ 6 • F216 (Nat.iterate (diff i) 6 a) r =
        dj i r ^ 6 • F216 (Nat.iterate (diff j) 6 a) r) ∧
      (dj i r ≠ 0 → dj j r ≠ 0 →
        (dj i r ^ 6)⁻¹ • F216 (Nat.iterate (diff i) 6 a) r =
          (dj j r ^ 6)⁻¹ • F216 (Nat.iterate (diff j) 6 a) r)) := by
  intro _ _ _ _ _
  exact ⟨fun b j r hb => (iter_step159 (E := E) j r 6 b hb).2,
    fun a i j r hi hj => overlap159 (E := E) a i j r hi hj⟩

end GmOffDiagOverlap159

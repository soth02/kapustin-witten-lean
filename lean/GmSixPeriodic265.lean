import GmOffDiagOverlap159
open scoped BigOperators
open GmOffDiagOverlap159
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmSixPeriodic265

theorem ephase_add_six265 (r : Fin 3 → ℝ) (k : Fin 3) (n : Fin 3 → ℤ) :
    ephase (r + (Pi.single k (6 : ℝ) : Fin 3 → ℝ)) n = ephase r n := by
  have hd : (∑ l : Fin 3, (n l : ℝ) * (r + (Pi.single k 6 : Fin 3 → ℝ)) l) =
      (∑ l : Fin 3, (n l : ℝ) * r l) + 6 * (n k : ℝ) := by
    fin_cases k <;> simp [Fin.sum_univ_three, Pi.single_apply] <;> ring
  unfold ephase
  rw [hd]
  have he : (((Real.pi / 3 * ((∑ l : Fin 3, (n l : ℝ) * r l) +
      6 * (n k : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (((Real.pi / 3 * ∑ l : Fin 3, (n l : ℝ) * r l : ℝ) : ℂ) * Complex.I) +
        (n k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem dj_add_six265 (j k : Fin 3) (r : Fin 3 → ℝ) :
    dj j (r + (Pi.single k (6 : ℝ) : Fin 3 → ℝ)) = dj j r := by
  by_cases h : j = k
  · subst j
    unfold dj
    simp only [Pi.add_apply, Pi.single_eq_same]
    have he : -(((Real.pi / 3 * (r k + 6) : ℝ) : ℂ)) * Complex.I =
        -(((Real.pi / 3 * r k : ℝ) : ℂ)) * Complex.I +
          ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [dj, Pi.single_apply, Ne.symm h, h]

theorem F216_add_six265 {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (b : (Fin 3 → ℤ) → E) (k : Fin 3) (r : Fin 3 → ℝ) :
    F216 b (r + (Pi.single k (6 : ℝ) : Fin 3 → ℝ)) = F216 b r := by
  unfold F216
  simp only [ephase_add_six265]

theorem G_six_periodic265 {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (a : ℝ × ℝ → (Fin 3 → ℤ) → E) :
    let Q : Fin 3 → ℝ × ℝ → (Fin 3 → ℝ) → E := fun k p r =>
      (dj k r ^ 6)⁻¹ • F216 (Nat.iterate (diff k) 6 (a p)) r
    let G : (ℝ × ℝ) × (Fin 3 → ℝ) → E := fun q =>
      if dj 0 q.2 ≠ 0 then Q 0 q.1 q.2
      else if dj 1 q.2 ≠ 0 then Q 1 q.1 q.2
      else if dj 2 q.2 ≠ 0 then Q 2 q.1 q.2
      else F216 (a q.1) q.2
    ∀ (p : ℝ × ℝ) (r : Fin 3 → ℝ) (k : Fin 3),
      G (p, r + (Pi.single k (6 : ℝ) : Fin 3 → ℝ)) = G (p, r) ∧
        G (p, r - (Pi.single k (6 : ℝ) : Fin 3 → ℝ)) = G (p, r) := by
  intro Q G
  have hp (p : ℝ × ℝ) (r : Fin 3 → ℝ) (k : Fin 3) :
      G (p, r + Pi.single k 6) = G (p, r) := by
    simp only [G, Q, dj_add_six265, F216_add_six265]
  intro p r k
  refine ⟨hp p r k, ?_⟩
  have hm := hp p (r - Pi.single k 6) k
  rw [sub_add_cancel] at hm
  exact hm.symm
end GmSixPeriodic265

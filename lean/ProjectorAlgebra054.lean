/-
Packet 054 -- the projector laws for the ACTUAL accepted052 matrices.

Symmetry (self-adjointness of the literal action), idempotence, pairwise
orthogonality, the resolution `P0 + P1 + P2 = I`, the spectral action of
`H = -Omega^2` as `0*P0 + 1*P1 + 4*P2`, and the Euclidean Parseval identity
    sum_k sqNorm054 (P_k x) = sqNorm054 x.
No structural hypothesis is assumed: every law is proved from the frozen closed
form in `ProjectorData054`, which is entry-for-entry equal to `channel052.projectors()`.
-/
import ProjectorData054

set_option autoImplicit false

namespace KWProjector054

open Finset

/-! ### 0. Reindexing along the orbit involution -/

/-- `m054` is a permutation of `Fin 48`, so summing along it changes nothing. -/
theorem sum_m054 (f : Fin 48 → ℝ) : ∑ i : Fin 48, f (m054 i) = ∑ i : Fin 48, f i := by
  have := Equiv.sum_comp (Function.Involutive.toPerm m054 m054_involutive) f
  simpa using this

/-! ### 1. Resolution of the identity -/

theorem project054_resolution (x : Fin 48 → ℝ) (i : Fin 48) :
    ∑ k : Fin 3, project054 k x i = x i := by
  rw [Fin.sum_univ_three, project054_zero, project054_one, project054_two]
  by_cases hp : paired054 i = true
  · simp only [hp, if_true]; ring
  · simp only [hp, Bool.false_eq_true, if_false]; ring

/-! ### 2. Idempotence -/

theorem project054_idem_zero (x : Fin 48 → ℝ) (i : Fin 48) :
    project054 0 (project054 0 x) i = project054 0 x i := by
  have hs := sgn054_mul_self i
  by_cases hp : paired054 i = true
  · have hpp := partner054_paired i hp
    have hinv := partner054_involutive i hp
    have hsg := sgn054_partner hp
    simp only [project054_zero, hp, hpp, hinv, hsg, if_true]
    linear_combination (x i / 4) * hs
  · simp [project054_zero, hp]

theorem project054_idem_one (x : Fin 48 → ℝ) (i : Fin 48) :
    project054 1 (project054 1 x) i = project054 1 x i := by
  by_cases hp : paired054 i = true <;> simp [project054_one, hp]

theorem project054_idem_two (x : Fin 48 → ℝ) (i : Fin 48) :
    project054 2 (project054 2 x) i = project054 2 x i := by
  have hs := sgn054_mul_self i
  by_cases hp : paired054 i = true
  · have hpp := partner054_paired i hp
    have hinv := partner054_involutive i hp
    have hsg := sgn054_partner hp
    simp only [project054_two, hp, hpp, hinv, hsg, if_true]
    linear_combination (x i / 4) * hs
  · simp [project054_two, hp]

/-! ### 3. Pairwise orthogonality -/

theorem project054_orth_zero_two (x : Fin 48 → ℝ) (i : Fin 48) :
    project054 0 (project054 2 x) i = 0 := by
  have hs := sgn054_mul_self i
  by_cases hp : paired054 i = true
  · have hpp := partner054_paired i hp
    have hinv := partner054_involutive i hp
    have hsg := sgn054_partner hp
    simp only [project054_zero, project054_two, hp, hpp, hinv, hsg, if_true]
    linear_combination (-(x i) / 4) * hs
  · simp [project054_zero, hp]

theorem project054_orth_two_zero (x : Fin 48 → ℝ) (i : Fin 48) :
    project054 2 (project054 0 x) i = 0 := by
  have hs := sgn054_mul_self i
  by_cases hp : paired054 i = true
  · have hpp := partner054_paired i hp
    have hinv := partner054_involutive i hp
    have hsg := sgn054_partner hp
    simp only [project054_two, project054_zero, hp, hpp, hinv, hsg, if_true]
    linear_combination (-(x i) / 4) * hs
  · simp [project054_two, hp]

theorem project054_orth_zero_one (x : Fin 48 → ℝ) (i : Fin 48) :
    project054 0 (project054 1 x) i = 0 := by
  by_cases hp : paired054 i = true
  · have hpp := partner054_paired i hp
    simp [project054_zero, project054_one, hp, hpp]
  · simp [project054_zero, hp]

theorem project054_orth_one_zero (x : Fin 48 → ℝ) (i : Fin 48) :
    project054 1 (project054 0 x) i = 0 := by
  by_cases hp : paired054 i = true
  · simp [project054_one, hp]
  · simp [project054_one, project054_zero, hp]

theorem project054_orth_two_one (x : Fin 48 → ℝ) (i : Fin 48) :
    project054 2 (project054 1 x) i = 0 := by
  by_cases hp : paired054 i = true
  · have hpp := partner054_paired i hp
    simp [project054_two, project054_one, hp, hpp]
  · simp [project054_two, hp]

theorem project054_orth_one_two (x : Fin 48 → ℝ) (i : Fin 48) :
    project054 1 (project054 2 x) i = 0 := by
  by_cases hp : paired054 i = true
  · simp [project054_one, hp]
  · simp [project054_one, project054_two, hp]

/-! ### 4. The spectral action of the actual `H = -Omega^2`.

`hAct054` is written down from the pinned 48x48 matrix `channel052.hmat()`
independently of the projectors (entry-for-entry receipt:
`build/parent/closed-form-correspondence.json`, key `H_exact_match`), and is
here shown to equal `0*P0 + 1*P1 + 4*P2`. -/
noncomputable def hAct054 (x : Fin 48 → ℝ) (i : Fin 48) : ℝ :=
  if paired054 i then 2 * (x i - sgn054 i * x (partner054 i)) else x i

theorem hAct054_spectral (x : Fin 48 → ℝ) (i : Fin 48) :
    hAct054 x i = 0 * project054 0 x i + 1 * project054 1 x i + 4 * project054 2 x i := by
  rw [project054_zero, project054_one, project054_two, hAct054]
  by_cases hp : paired054 i = true
  · simp only [hp, if_true]; ring
  · simp only [hp, Bool.false_eq_true, if_false]; ring

/-! ### 5. Euclidean Parseval -/

/-- Pointwise: the three projected squares at one slot recombine to the average of
the slot and its orbit partner. -/
theorem sum_sq_project054 (x : Fin 48 → ℝ) (i : Fin 48) :
    ∑ k : Fin 3, (project054 k x i) ^ 2 = ((x i) ^ 2 + (x (m054 i)) ^ 2) / 2 := by
  have hs := sgn054_mul_self i
  rw [Fin.sum_univ_three, project054_zero, project054_one, project054_two]
  by_cases hp : paired054 i = true
  · rw [m054_of_paired hp]
    simp only [hp, if_true]
    linear_combination ((x (partner054 i)) ^ 2 / 2) * hs
  · rw [m054_of_fixed (by simpa using hp)]
    simp only [hp, Bool.false_eq_true, if_false]
    ring

/-- The actual Parseval identity for the three accepted projectors. -/
theorem parseval054 (x : Fin 48 → ℝ) :
    ∑ k : Fin 3, sqNorm054 (project054 k x) = sqNorm054 x := by
  have h1 : ∑ k : Fin 3, sqNorm054 (project054 k x)
      = ∑ i : Fin 48, ∑ k : Fin 3, (project054 k x i) ^ 2 := by
    simp only [sqNorm054]; exact Finset.sum_comm
  have h4 : ∑ i : Fin 48, (x (m054 i)) ^ 2 = ∑ i : Fin 48, (x i) ^ 2 :=
    sum_m054 (fun i => (x i) ^ 2)
  rw [h1, Finset.sum_congr rfl (fun i _ => sum_sq_project054 x i), ← Finset.sum_div,
    Finset.sum_add_distrib, h4, sqNorm054]
  ring

/-! ### 6. Symmetry (self-adjointness) of the literal action -/

/-- A function that is odd along the orbit involution has zero total sum. -/
theorem sum_eq_zero_of_anti054 (f : Fin 48 → ℝ) (hf : ∀ i, f (m054 i) = -f i) :
    ∑ i : Fin 48, f i = 0 := by
  have h1 : ∑ i : Fin 48, f i = ∑ i : Fin 48, f (m054 i) := (sum_m054 f).symm
  have h2 : ∑ i : Fin 48, f (m054 i) = -∑ i : Fin 48, f i := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => hf i
  linarith [h1.trans h2]

theorem project054_symm_zero (x y : Fin 48 → ℝ) :
    ∑ i : Fin 48, project054 0 x i * y i = ∑ i : Fin 48, x i * project054 0 y i := by
  have hsub : ∑ i : Fin 48, (project054 0 x i * y i - x i * project054 0 y i) = 0 := by
    refine sum_eq_zero_of_anti054 _ fun i => ?_
    by_cases hp : paired054 i = true
    · have hpp := partner054_paired i hp
      have hinv := partner054_involutive i hp
      have hsg := sgn054_partner hp
      rw [m054_of_paired hp]
      simp only [project054_zero, hp, hpp, hinv, hsg, if_true]; ring
    · have hpf : paired054 i = false := by simpa using hp
      rw [m054_of_fixed hpf]
      simp only [project054_zero, hpf, Bool.false_eq_true, if_false]; ring
  rw [Finset.sum_sub_distrib] at hsub; linarith

theorem project054_symm_one (x y : Fin 48 → ℝ) :
    ∑ i : Fin 48, project054 1 x i * y i = ∑ i : Fin 48, x i * project054 1 y i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hp : paired054 i = true
  · simp [project054_one, hp]
  · simp [project054_one, hp]

theorem project054_symm_two (x y : Fin 48 → ℝ) :
    ∑ i : Fin 48, project054 2 x i * y i = ∑ i : Fin 48, x i * project054 2 y i := by
  have hsub : ∑ i : Fin 48, (project054 2 x i * y i - x i * project054 2 y i) = 0 := by
    refine sum_eq_zero_of_anti054 _ fun i => ?_
    by_cases hp : paired054 i = true
    · have hpp := partner054_paired i hp
      have hinv := partner054_involutive i hp
      have hsg := sgn054_partner hp
      rw [m054_of_paired hp]
      simp only [project054_two, hp, hpp, hinv, hsg, if_true]; ring
    · have hpf : paired054 i = false := by simpa using hp
      rw [m054_of_fixed hpf]
      simp only [project054_two, hpf, Bool.false_eq_true, if_false]; ring
  rw [Finset.sum_sub_distrib] at hsub; linarith

theorem project054_symm (k : Fin 3) (x y : Fin 48 → ℝ) :
    ∑ i : Fin 48, project054 k x i * y i = ∑ i : Fin 48, x i * project054 k y i := by
  fin_cases k
  · exact project054_symm_zero x y
  · exact project054_symm_one x y
  · exact project054_symm_two x y

end KWProjector054

#print axioms KWProjector054.parseval054
#print axioms KWProjector054.project054_resolution
#print axioms KWProjector054.project054_idem_zero
#print axioms KWProjector054.project054_orth_zero_two
#print axioms KWProjector054.hAct054_spectral
#print axioms KWProjector054.project054_symm

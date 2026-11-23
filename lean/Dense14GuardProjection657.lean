import Dense14Data657
set_option autoImplicit false
open scoped Matrix BigOperators
namespace Dense14Structural657

noncomputable def correctionOf (R : Fin 8 → List (List (List ℚ)))
    (l : Fin 8) (i j : Fin 48) : ℝ :=
  ∑ g : Fin 8, if i.val ∈ idx g ∧ j.val ∈ idx g then
    (((((R g).getD l.val []).getD ((idx g).idxOf i.val) []).getD
      ((idx g).idxOf j.val) 0 : ℚ) : ℝ) else 0

theorem guard_projection14 (R : Fin 8 → List (List (List ℚ)))
    (l : Fin 8) (j : Fin 48) :
    correctionOf R l 14 j = if j.val ∈ idx 0 then
      (((((R 0).getD l.val []).getD 2 []).getD ((idx 0).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := by
  unfold correctionOf
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · norm_num [idx, List.idxOf_cons, Fin.coe_ofNat_eq_mod]
  · intro g _ hg
    have hn : (14 : ℕ) ∉ idx g := by
      fin_cases g <;> norm_num [idx, Fin.ext_iff, Fin.coe_ofNat_eq_mod] at hg ⊢
    change (if (14 : ℕ) ∈ idx g ∧ j.val ∈ idx g then _ else 0) = 0
    exact if_neg (fun h => hn h.1)
  · simp

theorem guard_projection14_literal (l : Fin 8) (j : Fin 48) :
    Cj l 14 j = if j.val ∈ idx 0 then
      (((((raw 0).getD l.val []).getD 2 []).getD ((idx 0).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := guard_projection14 raw l j

end Dense14Structural657

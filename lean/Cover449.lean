import R5Transfer449
noncomputable section
set_option autoImplicit false
open Set
namespace KWSeam449
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWSeam435 KWSeam435S

noncomputable def shift (k : ℕ) (z : Fin 3 → ℤ) (p : Point) : Point :=
  fun i => if h : i.val < 3 then p i + 2 * a k * (z ⟨i.val, h⟩ : ℝ) else p i

theorem scalar_cover (b x : ℝ) (hb : 0 < b)
    (hx : ∀ m : ℤ, x ≠ (2 * m + 1) * b) :
    ∃ m : ℤ, -b < x - 2 * b * m ∧ x - 2 * b * m < b := by
  let m : ℤ := ⌊(x + b) / (2 * b)⌋
  have hlo := Int.floor_le ((x + b) / (2 * b))
  have hhi := Int.lt_floor_add_one ((x + b) / (2 * b))
  have hl : (m : ℝ) * (2 * b) ≤ x + b := (le_div_iff₀ (by positivity)).mp hlo
  have hh : x + b < ((m : ℝ) + 1) * (2 * b) := (div_lt_iff₀ (by positivity)).mp hhi
  refine ⟨m, ?_, by nlinarith⟩
  have hne := hx (m - 1)
  push_cast at hne
  have he : x - 2 * b * m ≠ -b := by
    intro he
    apply hne
    nlinarith
  exact lt_of_le_of_ne (by nlinarith) (Ne.symm he)

theorem translate_cover (k : ℕ) (p : Point) (hp : p ∈ Slab)
    (hoff : p ∉ SeamGrid k) :
    ∃ (z : Fin 3 → ℤ) (q : Point), q ∈ Q0box k ∧ p = shift k z q := by
  have hx : ∀ j : Fin 3, ∀ m : ℤ, p j.castSucc ≠ (2 * m + 1) * a k := by
    intro j m he
    apply hoff
    refine ⟨j.castSucc, ?_⟩
    have hj : j.castSucc ≠ (3 : Fin 4) := by
      have h := j.castSucc_lt_last
      exact ne_of_lt h
    simp only [seamZ, hj, if_false, mem_setOf_eq]
    exact ⟨m, he⟩
  choose z hz using fun j => scalar_cover (a k) (p j.castSucc) (a_pos k) (hx j)
  let q : Point := fun i => if h : i.val < 3 then p i - 2 * a k * (z ⟨i.val, h⟩ : ℝ) else p i
  refine ⟨z, q, ?_, ?_⟩
  · constructor
    · intro j
      simpa [q, Fin.isLt j] using hz j
    · simpa [q] using hp
  · funext i
    dsimp [shift, q]
    split_ifs <;> ring
end KWSeam449

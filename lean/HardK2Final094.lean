/-
Packet 094 parent join: the P094 consumer on the four ORIGINAL ordered raw
six-slot K2 blocks, together with the non-vacuity witnesses that a mutation
control cannot supply (a compiled nonzero entry value and a compiled strictly
positive value of the very quadratic form the theorem bounds).

Everything below is proved from `HardCorrespondence094`, whose `K2E094` table is
the literal Laurent serialisation of the accepted `channel051.kmat(2, block)`
entries on `channel051.BLOCKS6`, in the unnormalised column convention.
-/
import HardCorrespondence094

set_option autoImplicit false

namespace KWHardK2094

/-- **P094.**  For every real `h` with `0 < h < 1`, every one of the four fixed
ordered hard blocks, and every real six-vector, the literal quadratic form of the
original raw `K_2` block is nonnegative. -/
theorem hardK2_psd094_consumer (b : Fin 4) (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (v : Fin 6 → ℝ) :
    0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, v i * K2block094 b h i j * v j :=
  hardK2_psd094 b h h0 h1 v

/-- The frozen ordered slot lists are exactly `channel051.BLOCKS6`. -/
theorem slots094_spec :
    slots094 0 = [2, 3, 12, 28, 29, 38] ∧ slots094 1 = [4, 5, 14, 26, 27, 36] ∧
    slots094 2 = [6, 16, 18, 31, 44, 46] ∧ slots094 3 = [7, 20, 22, 30, 40, 42] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Non-vacuity 1: the block data is not the zero matrix. -/
theorem K2block094_entry_value : K2block094 0 (1/2) 0 0 = 40/3 := by
  have hs : (Real.sqrt (1 - ((1:ℝ)/2) ^ 2)) ^ 2 = 3/4 := by
    rw [Real.sq_sqrt] <;> norm_num
  rw [Kb094_0_0_0, Ke094_0_0_0, hs]
  norm_num

/-- First standard basis vector, written so that every component reduces by `rfl`. -/
noncomputable def wit094 : Fin 6 → ℝ := fun i => match i.val with | 0 => 1 | _ => 0

theorem wit094_0 : wit094 0 = 1 := rfl
theorem wit094_1 : wit094 1 = 0 := rfl
theorem wit094_2 : wit094 2 = 0 := rfl
theorem wit094_3 : wit094 3 = 0 := rfl
theorem wit094_4 : wit094 4 = 0 := rfl
theorem wit094_5 : wit094 5 = 0 := rfl

/-- Non-vacuity 2: the very form bounded by `hardK2_psd094` takes a strictly
positive value, so the theorem is not about an identically zero quantity. -/
theorem hardK2_psd094_nonvacuous :
    ∃ (b : Fin 4) (h : ℝ) (v : Fin 6 → ℝ), 0 < h ∧ h < 1 ∧
      0 < ∑ i : Fin 6, ∑ j : Fin 6, v i * K2block094 b h i j * v j := by
  refine ⟨0, 1/2, wit094, by norm_num, by norm_num, ?_⟩
  have hs : (Real.sqrt (1 - ((1:ℝ)/2) ^ 2)) ^ 2 = 3/4 := by
    rw [Real.sq_sqrt] <;> norm_num
  simp only [Fin.sum_univ_six, wit094_0, wit094_1, wit094_2, wit094_3, wit094_4,
    wit094_5, Kb094_0_0_0, Ke094_0_0_0]
  norm_num [hs]

end KWHardK2094

/-
Packet 097 -- the parent's sign application.

The accepted 062 partition is identified with the accepted 094/095 ordered blocks
EXPLICITLY (062 labels quartets before pairs):

    062 block 0..3   = hard   block 0..3   (`hardSlot096`)
    062 block 4..5   = quartet block 0..1  (`quartSlot096`)
    062 block 6..13  = pair    block 0..7  (`pairSlot096`)

Each `blockSet062 p = {slot p 0, ..., slot p k}` below is `rfl`, so the mapping is
read off the accepted data rather than asserted.  Given the ordered restriction
identities for the ACTUAL matrix, all fourteen accepted signs are applied here and
`physicalK2_nonneg097_of_restrictions` is unconditional in the block signs.

`noncomputable` on every real-valued definition (PI check angular-054-claude-02).
-/
import PhysicalK2Final097

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSigns097

open Finset KWPhysK2096 KWCoords096 KWMatrix062

theorem reindex_hard0_097 (g : Fin 48 → ℝ) :
    ∑ a ∈ blockSet062 0, g a = ∑ i : Fin 6, g (hardSlot096 0 i) := by
  rw [show blockSet062 0 =
      ({hardSlot096 0 0, hardSlot096 0 1, hardSlot096 0 2,
        hardSlot096 0 3, hardSlot096 0 4, hardSlot096 0 5} : Finset (Fin 48)) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Fin.sum_univ_six]
  ring

theorem reindex_hard1_097 (g : Fin 48 → ℝ) :
    ∑ a ∈ blockSet062 1, g a = ∑ i : Fin 6, g (hardSlot096 1 i) := by
  rw [show blockSet062 1 =
      ({hardSlot096 1 0, hardSlot096 1 1, hardSlot096 1 2,
        hardSlot096 1 3, hardSlot096 1 4, hardSlot096 1 5} : Finset (Fin 48)) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Fin.sum_univ_six]
  ring

theorem reindex_hard2_097 (g : Fin 48 → ℝ) :
    ∑ a ∈ blockSet062 2, g a = ∑ i : Fin 6, g (hardSlot096 2 i) := by
  rw [show blockSet062 2 =
      ({hardSlot096 2 0, hardSlot096 2 1, hardSlot096 2 2,
        hardSlot096 2 3, hardSlot096 2 4, hardSlot096 2 5} : Finset (Fin 48)) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Fin.sum_univ_six]
  ring

theorem reindex_hard3_097 (g : Fin 48 → ℝ) :
    ∑ a ∈ blockSet062 3, g a = ∑ i : Fin 6, g (hardSlot096 3 i) := by
  rw [show blockSet062 3 =
      ({hardSlot096 3 0, hardSlot096 3 1, hardSlot096 3 2,
        hardSlot096 3 3, hardSlot096 3 4, hardSlot096 3 5} : Finset (Fin 48)) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Fin.sum_univ_six]
  ring

theorem reindex_quart4_097 (g : Fin 48 → ℝ) :
    ∑ a ∈ blockSet062 4, g a = ∑ i : Fin 4, g (quartSlot096 0 i) := by
  rw [show blockSet062 4 =
      ({quartSlot096 0 0, quartSlot096 0 1, quartSlot096 0 2,
        quartSlot096 0 3} : Finset (Fin 48)) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Fin.sum_univ_four]
  ring

theorem reindex_quart5_097 (g : Fin 48 → ℝ) :
    ∑ a ∈ blockSet062 5, g a = ∑ i : Fin 4, g (quartSlot096 1 i) := by
  rw [show blockSet062 5 =
      ({quartSlot096 1 0, quartSlot096 1 1, quartSlot096 1 2,
        quartSlot096 1 3} : Finset (Fin 48)) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Fin.sum_univ_four]
  ring

theorem reindex_pair6_097 (g : Fin 48 → ℝ) :
    ∑ a ∈ blockSet062 6, g a = ∑ i : Fin 2, g (pairSlot096 0 i) := by
  rw [show blockSet062 6 = ({pairSlot096 0 0, pairSlot096 0 1} : Finset (Fin 48)) from rfl,
    Finset.sum_pair (by decide), Fin.sum_univ_two]

theorem reindex_pair7_097 (g : Fin 48 → ℝ) :
    ∑ a ∈ blockSet062 7, g a = ∑ i : Fin 2, g (pairSlot096 1 i) := by
  rw [show blockSet062 7 = ({pairSlot096 1 0, pairSlot096 1 1} : Finset (Fin 48)) from rfl,
    Finset.sum_pair (by decide), Fin.sum_univ_two]

theorem reindex_pair8_097 (g : Fin 48 → ℝ) :
    ∑ a ∈ blockSet062 8, g a = ∑ i : Fin 2, g (pairSlot096 2 i) := by
  rw [show blockSet062 8 = ({pairSlot096 2 0, pairSlot096 2 1} : Finset (Fin 48)) from rfl,
    Finset.sum_pair (by decide), Fin.sum_univ_two]

theorem reindex_pair9_097 (g : Fin 48 → ℝ) :
    ∑ a ∈ blockSet062 9, g a = ∑ i : Fin 2, g (pairSlot096 3 i) := by
  rw [show blockSet062 9 = ({pairSlot096 3 0, pairSlot096 3 1} : Finset (Fin 48)) from rfl,
    Finset.sum_pair (by decide), Fin.sum_univ_two]

theorem reindex_pair10_097 (g : Fin 48 → ℝ) :
    ∑ a ∈ blockSet062 10, g a = ∑ i : Fin 2, g (pairSlot096 4 i) := by
  rw [show blockSet062 10 = ({pairSlot096 4 0, pairSlot096 4 1} : Finset (Fin 48)) from rfl,
    Finset.sum_pair (by decide), Fin.sum_univ_two]

theorem reindex_pair11_097 (g : Fin 48 → ℝ) :
    ∑ a ∈ blockSet062 11, g a = ∑ i : Fin 2, g (pairSlot096 5 i) := by
  rw [show blockSet062 11 = ({pairSlot096 5 0, pairSlot096 5 1} : Finset (Fin 48)) from rfl,
    Finset.sum_pair (by decide), Fin.sum_univ_two]

theorem reindex_pair12_097 (g : Fin 48 → ℝ) :
    ∑ a ∈ blockSet062 12, g a = ∑ i : Fin 2, g (pairSlot096 6 i) := by
  rw [show blockSet062 12 = ({pairSlot096 6 0, pairSlot096 6 1} : Finset (Fin 48)) from rfl,
    Finset.sum_pair (by decide), Fin.sum_univ_two]

theorem reindex_pair13_097 (g : Fin 48 → ℝ) :
    ∑ a ∈ blockSet062 13, g a = ∑ i : Fin 2, g (pairSlot096 7 i) := by
  rw [show blockSet062 13 = ({pairSlot096 7 0, pairSlot096 7 1} : Finset (Fin 48)) from rfl,
    Finset.sum_pair (by decide), Fin.sum_univ_two]

/-- **All fourteen accepted signs, applied to the actual matrix.**  The only
inputs are the ordered restriction identities; nothing here assumes positivity. -/
theorem blocks_nonneg097 (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hhard : ∀ (b : Fin 4) (i j : Fin 6),
      Kc096 (Kphys2_096 h) (hardSlot096 b i) (hardSlot096 b j) = KWHardK2094.K2block094 b h i j)
    (hpair : ∀ (b : Fin 8) (i j : Fin 2),
      Kc096 (Kphys2_096 h) (pairSlot096 b i) (pairSlot096 b j) = KWRemaining095.K2pair095 b h i j)
    (hquart : ∀ (b : Fin 2) (i j : Fin 4),
      Kc096 (Kphys2_096 h) (quartSlot096 b i) (quartSlot096 b j) = KWRemaining095.K2quartet095 b h i j)
    (y : Fin 48 → ℝ) (p : Fin 14) :
    0 ≤ ∑ a ∈ blockSet062 p, ∑ b ∈ blockSet062 p,
          y a * Kc096 (Kphys2_096 h) a b * y b := by
  fin_cases p
  · show 0 ≤ ∑ a ∈ blockSet062 0, ∑ b ∈ blockSet062 0,
          y a * Kc096 (Kphys2_096 h) a b * y b
    simp only [reindex_hard0_097]
    simpa only [hhard 0] using
      KWHardK2094.hardK2_psd094_consumer 0 h h0 h1 (fun i => y (hardSlot096 0 i))
  · show 0 ≤ ∑ a ∈ blockSet062 1, ∑ b ∈ blockSet062 1,
          y a * Kc096 (Kphys2_096 h) a b * y b
    simp only [reindex_hard1_097]
    simpa only [hhard 1] using
      KWHardK2094.hardK2_psd094_consumer 1 h h0 h1 (fun i => y (hardSlot096 1 i))
  · show 0 ≤ ∑ a ∈ blockSet062 2, ∑ b ∈ blockSet062 2,
          y a * Kc096 (Kphys2_096 h) a b * y b
    simp only [reindex_hard2_097]
    simpa only [hhard 2] using
      KWHardK2094.hardK2_psd094_consumer 2 h h0 h1 (fun i => y (hardSlot096 2 i))
  · show 0 ≤ ∑ a ∈ blockSet062 3, ∑ b ∈ blockSet062 3,
          y a * Kc096 (Kphys2_096 h) a b * y b
    simp only [reindex_hard3_097]
    simpa only [hhard 3] using
      KWHardK2094.hardK2_psd094_consumer 3 h h0 h1 (fun i => y (hardSlot096 3 i))
  · show 0 ≤ ∑ a ∈ blockSet062 4, ∑ b ∈ blockSet062 4,
          y a * Kc096 (Kphys2_096 h) a b * y b
    simp only [reindex_quart4_097]
    simpa only [hquart 0] using
      KWRemaining095.remaining4_psd095 0 h h0 h1 (fun i => y (quartSlot096 0 i))
  · show 0 ≤ ∑ a ∈ blockSet062 5, ∑ b ∈ blockSet062 5,
          y a * Kc096 (Kphys2_096 h) a b * y b
    simp only [reindex_quart5_097]
    simpa only [hquart 1] using
      KWRemaining095.remaining4_psd095 1 h h0 h1 (fun i => y (quartSlot096 1 i))
  · show 0 ≤ ∑ a ∈ blockSet062 6, ∑ b ∈ blockSet062 6,
          y a * Kc096 (Kphys2_096 h) a b * y b
    simp only [reindex_pair6_097]
    simpa only [hpair 0] using
      KWRemaining095.remaining2_psd095 0 h h0 h1 (fun i => y (pairSlot096 0 i))
  · show 0 ≤ ∑ a ∈ blockSet062 7, ∑ b ∈ blockSet062 7,
          y a * Kc096 (Kphys2_096 h) a b * y b
    simp only [reindex_pair7_097]
    simpa only [hpair 1] using
      KWRemaining095.remaining2_psd095 1 h h0 h1 (fun i => y (pairSlot096 1 i))
  · show 0 ≤ ∑ a ∈ blockSet062 8, ∑ b ∈ blockSet062 8,
          y a * Kc096 (Kphys2_096 h) a b * y b
    simp only [reindex_pair8_097]
    simpa only [hpair 2] using
      KWRemaining095.remaining2_psd095 2 h h0 h1 (fun i => y (pairSlot096 2 i))
  · show 0 ≤ ∑ a ∈ blockSet062 9, ∑ b ∈ blockSet062 9,
          y a * Kc096 (Kphys2_096 h) a b * y b
    simp only [reindex_pair9_097]
    simpa only [hpair 3] using
      KWRemaining095.remaining2_psd095 3 h h0 h1 (fun i => y (pairSlot096 3 i))
  · show 0 ≤ ∑ a ∈ blockSet062 10, ∑ b ∈ blockSet062 10,
          y a * Kc096 (Kphys2_096 h) a b * y b
    simp only [reindex_pair10_097]
    simpa only [hpair 4] using
      KWRemaining095.remaining2_psd095 4 h h0 h1 (fun i => y (pairSlot096 4 i))
  · show 0 ≤ ∑ a ∈ blockSet062 11, ∑ b ∈ blockSet062 11,
          y a * Kc096 (Kphys2_096 h) a b * y b
    simp only [reindex_pair11_097]
    simpa only [hpair 5] using
      KWRemaining095.remaining2_psd095 5 h h0 h1 (fun i => y (pairSlot096 5 i))
  · show 0 ≤ ∑ a ∈ blockSet062 12, ∑ b ∈ blockSet062 12,
          y a * Kc096 (Kphys2_096 h) a b * y b
    simp only [reindex_pair12_097]
    simpa only [hpair 6] using
      KWRemaining095.remaining2_psd095 6 h h0 h1 (fun i => y (pairSlot096 6 i))
  · show 0 ≤ ∑ a ∈ blockSet062 13, ∑ b ∈ blockSet062 13,
          y a * Kc096 (Kphys2_096 h) a b * y b
    simp only [reindex_pair13_097]
    simpa only [hpair 7] using
      KWRemaining095.remaining2_psd095 7 h h0 h1 (fun i => y (pairSlot096 7 i))

/-- **P097, reduced to the ordered restriction identities and the cross-block
zeros of the ACTUAL matrix.**  Every one of the fourteen accepted block signs is
discharged; no positivity premise survives. -/
theorem physicalK2_nonneg097_of_restrictions (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hcross : ∀ a b : Fin 48, blockOf062 a ≠ blockOf062 b → Kc096 (Kphys2_096 h) a b = 0)
    (hhard : ∀ (b : Fin 4) (i j : Fin 6),
      Kc096 (Kphys2_096 h) (hardSlot096 b i) (hardSlot096 b j) = KWHardK2094.K2block094 b h i j)
    (hpair : ∀ (b : Fin 8) (i j : Fin 2),
      Kc096 (Kphys2_096 h) (pairSlot096 b i) (pairSlot096 b j) = KWRemaining095.K2pair095 b h i j)
    (hquart : ∀ (b : Fin 2) (i j : Fin 4),
      Kc096 (Kphys2_096 h) (quartSlot096 b i) (quartSlot096 b j) = KWRemaining095.K2quartet095 b h i j)
    (z : Fin 48 → ℝ) :
    0 ≤ physForm096 h z :=
  physicalK2_nonneg096_of_blockSets h h0 h1 hcross
    (fun y p => blocks_nonneg097 h h0 h1 hhard hpair hquart y p) z

end KWSigns097

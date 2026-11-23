import PoleRotationData065

set_option autoImplicit false
set_option maxRecDepth 8000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
# Packet 065, helper lane A: the generator kernel.

* `neg_omega_sq_eq_hAct065` : `-Omega065^2` is the literal accepted matrix `hAct054`
  (checked exactly, entry for entry, in Python before this module was written).
* `project_zero_of_hAct_zero065` / `project_zero_of_omega_zero065` : a vector killed by
  `hAct054` -- in particular one killed by the generator `Omega065` -- lies in the
  `k = 0` projector sector, i.e. `project054 0` fixes it.
-/

namespace KWPole065

open KWProjector054 KWDensity055

/-! ### Fin 24 literal values (all by `rfl`; needed so that `simp` can normalise the
`Fin 48` indices produced by `fst065` / `snd065`). -/

theorem valF24_065_0 : ((0 : Fin 24) : ℕ) = 0 := rfl
theorem valF24_065_1 : ((1 : Fin 24) : ℕ) = 1 := rfl
theorem valF24_065_2 : ((2 : Fin 24) : ℕ) = 2 := rfl
theorem valF24_065_3 : ((3 : Fin 24) : ℕ) = 3 := rfl
theorem valF24_065_4 : ((4 : Fin 24) : ℕ) = 4 := rfl
theorem valF24_065_5 : ((5 : Fin 24) : ℕ) = 5 := rfl
theorem valF24_065_6 : ((6 : Fin 24) : ℕ) = 6 := rfl
theorem valF24_065_7 : ((7 : Fin 24) : ℕ) = 7 := rfl
theorem valF24_065_8 : ((8 : Fin 24) : ℕ) = 8 := rfl
theorem valF24_065_9 : ((9 : Fin 24) : ℕ) = 9 := rfl
theorem valF24_065_10 : ((10 : Fin 24) : ℕ) = 10 := rfl
theorem valF24_065_11 : ((11 : Fin 24) : ℕ) = 11 := rfl
theorem valF24_065_12 : ((12 : Fin 24) : ℕ) = 12 := rfl
theorem valF24_065_13 : ((13 : Fin 24) : ℕ) = 13 := rfl
theorem valF24_065_14 : ((14 : Fin 24) : ℕ) = 14 := rfl
theorem valF24_065_15 : ((15 : Fin 24) : ℕ) = 15 := rfl
theorem valF24_065_16 : ((16 : Fin 24) : ℕ) = 16 := rfl
theorem valF24_065_17 : ((17 : Fin 24) : ℕ) = 17 := rfl
theorem valF24_065_18 : ((18 : Fin 24) : ℕ) = 18 := rfl
theorem valF24_065_19 : ((19 : Fin 24) : ℕ) = 19 := rfl
theorem valF24_065_20 : ((20 : Fin 24) : ℕ) = 20 := rfl
theorem valF24_065_21 : ((21 : Fin 24) : ℕ) = 21 := rfl
theorem valF24_065_22 : ((22 : Fin 24) : ℕ) = 22 := rfl
theorem valF24_065_23 : ((23 : Fin 24) : ℕ) = 23 := rfl

/-! ### 1. `-Omega065^2 = hAct054`

First collapse the inner `Omega065` with the frozen split/concatenation API, so that the
48 slot computations below never have to unfold a nested `cat055` match. -/

theorem omega_sq_eval065 (x : Fin 48 → ℝ) :
    Omega065 (Omega065 x) =
      cat055
        (fun i => J065 (fun k => J065 (fst065 x) k - snd065 x k) i
                    - (fst065 x i + J065 (snd065 x) i))
        (fun i => (J065 (fst065 x) i - snd065 x i)
                    + J065 (fun k => fst065 x k + J065 (snd065 x) k) i) := by
  simp only [Omega065, fst065_cat055, snd065_cat055]

theorem rowA065_0 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨0, by omega⟩) = hAct054 x ⟨0, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_1 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨1, by omega⟩) = hAct054 x ⟨1, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_2 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨2, by omega⟩) = hAct054 x ⟨2, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_3 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨3, by omega⟩) = hAct054 x ⟨3, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_4 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨4, by omega⟩) = hAct054 x ⟨4, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_5 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨5, by omega⟩) = hAct054 x ⟨5, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_6 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨6, by omega⟩) = hAct054 x ⟨6, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_7 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨7, by omega⟩) = hAct054 x ⟨7, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_8 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨8, by omega⟩) = hAct054 x ⟨8, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_9 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨9, by omega⟩) = hAct054 x ⟨9, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_10 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨10, by omega⟩) = hAct054 x ⟨10, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_11 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨11, by omega⟩) = hAct054 x ⟨11, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_12 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨12, by omega⟩) = hAct054 x ⟨12, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_13 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨13, by omega⟩) = hAct054 x ⟨13, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_14 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨14, by omega⟩) = hAct054 x ⟨14, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_15 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨15, by omega⟩) = hAct054 x ⟨15, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_16 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨16, by omega⟩) = hAct054 x ⟨16, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_17 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨17, by omega⟩) = hAct054 x ⟨17, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_18 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨18, by omega⟩) = hAct054 x ⟨18, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_19 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨19, by omega⟩) = hAct054 x ⟨19, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_20 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨20, by omega⟩) = hAct054 x ⟨20, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_21 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨21, by omega⟩) = hAct054 x ⟨21, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_22 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨22, by omega⟩) = hAct054 x ⟨22, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_23 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨23, by omega⟩) = hAct054 x ⟨23, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_24 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨24, by omega⟩) = hAct054 x ⟨24, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_25 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨25, by omega⟩) = hAct054 x ⟨25, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_26 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨26, by omega⟩) = hAct054 x ⟨26, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_27 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨27, by omega⟩) = hAct054 x ⟨27, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_28 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨28, by omega⟩) = hAct054 x ⟨28, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_29 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨29, by omega⟩) = hAct054 x ⟨29, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_30 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨30, by omega⟩) = hAct054 x ⟨30, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_31 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨31, by omega⟩) = hAct054 x ⟨31, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_32 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨32, by omega⟩) = hAct054 x ⟨32, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_33 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨33, by omega⟩) = hAct054 x ⟨33, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_34 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨34, by omega⟩) = hAct054 x ⟨34, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_35 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨35, by omega⟩) = hAct054 x ⟨35, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_36 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨36, by omega⟩) = hAct054 x ⟨36, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_37 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨37, by omega⟩) = hAct054 x ⟨37, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_38 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨38, by omega⟩) = hAct054 x ⟨38, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_39 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨39, by omega⟩) = hAct054 x ⟨39, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_40 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨40, by omega⟩) = hAct054 x ⟨40, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_41 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨41, by omega⟩) = hAct054 x ⟨41, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_42 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨42, by omega⟩) = hAct054 x ⟨42, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_43 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨43, by omega⟩) = hAct054 x ⟨43, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_44 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨44, by omega⟩) = hAct054 x ⟨44, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_45 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨45, by omega⟩) = hAct054 x ⟨45, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_46 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨46, by omega⟩) = hAct054 x ⟨46, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem rowA065_47 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x) ⟨47, by omega⟩) = hAct054 x ⟨47, by omega⟩ := by
  rw [omega_sq_eval065]
  simp [cat055, J065, fst065, snd065, hAct054, paired054, blk054, sgn054,
      sgnPos054, partner054,
      valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3, valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9, valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14, valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19, valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
  ring

theorem neg_omega_sq_eq_hAct065 (x : Fin 48 → ℝ) :
    -(Omega065 (Omega065 x)) = hAct054 x := by
  funext i
  simp only [Pi.neg_apply]
  fin_cases i
  · exact rowA065_0 x
  · exact rowA065_1 x
  · exact rowA065_2 x
  · exact rowA065_3 x
  · exact rowA065_4 x
  · exact rowA065_5 x
  · exact rowA065_6 x
  · exact rowA065_7 x
  · exact rowA065_8 x
  · exact rowA065_9 x
  · exact rowA065_10 x
  · exact rowA065_11 x
  · exact rowA065_12 x
  · exact rowA065_13 x
  · exact rowA065_14 x
  · exact rowA065_15 x
  · exact rowA065_16 x
  · exact rowA065_17 x
  · exact rowA065_18 x
  · exact rowA065_19 x
  · exact rowA065_20 x
  · exact rowA065_21 x
  · exact rowA065_22 x
  · exact rowA065_23 x
  · exact rowA065_24 x
  · exact rowA065_25 x
  · exact rowA065_26 x
  · exact rowA065_27 x
  · exact rowA065_28 x
  · exact rowA065_29 x
  · exact rowA065_30 x
  · exact rowA065_31 x
  · exact rowA065_32 x
  · exact rowA065_33 x
  · exact rowA065_34 x
  · exact rowA065_35 x
  · exact rowA065_36 x
  · exact rowA065_37 x
  · exact rowA065_38 x
  · exact rowA065_39 x
  · exact rowA065_40 x
  · exact rowA065_41 x
  · exact rowA065_42 x
  · exact rowA065_43 x
  · exact rowA065_44 x
  · exact rowA065_45 x
  · exact rowA065_46 x
  · exact rowA065_47 x

/-! ### 2. `hAct054 x = 0` puts `x` in the `k = 0` sector -/

theorem project_zero_of_hAct_zero065 {x : Fin 48 → ℝ} (h : hAct054 x = 0) :
    project054 0 x = x := by
  funext i
  have hi : hAct054 x i = 0 := congrFun h i
  simp only [hAct054] at hi
  rw [project054_zero]
  by_cases hp : paired054 i = true
  · rw [if_pos hp] at hi
    rw [if_pos hp]
    linarith
  · rw [if_neg hp] at hi
    rw [if_neg hp]
    exact hi.symm

/-! ### 3. `Omega065 x = 0` puts `x` in the `k = 0` sector -/

theorem Omega065_zero065 : Omega065 (0 : Fin 48 → ℝ) = (0 : Fin 48 → ℝ) := by
  funext a
  fin_cases a <;> simp [Omega065, cat055, J065, fst065, snd065]

theorem project_zero_of_omega_zero065 {x : Fin 48 → ℝ} (h : Omega065 x = 0) :
    project054 0 x = x := by
  have h2 : Omega065 (Omega065 x) = 0 := by rw [h]; exact Omega065_zero065
  have h3 : hAct054 x = 0 := by
    rw [← neg_omega_sq_eq_hAct065 x, h2, neg_zero]
  exact project_zero_of_hAct_zero065 h3

end KWPole065

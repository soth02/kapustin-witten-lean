import CPhysZeroCertificateBasis163
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open scoped Matrix
open KWCPhys363
namespace CPhysLiteralMeridianLTable196

/-! The source `L = kr 1 adT` (CPhysData.lean:24-36) against the frozen 576-entry table.
Each row is a separate lemma over a fresh column `k`; columns are split before anything
is unfolded, and the table match is only ever evaluated at two literal naturals. -/

/-- Verbatim copy of the let-bound table of the frozen statement. -/
noncomputable def tabLdef : Mat24 := fun i k =>
      match i.val, k.val with
      | 1, 2 => -1
      | 2, 1 => 1
      | 4, 5 => -1
      | 5, 4 => 1
      | 7, 8 => -1
      | 8, 7 => 1
      | 10, 11 => -1
      | 11, 10 => 1
      | 13, 14 => -1
      | 14, 13 => 1
      | 16, 17 => -1
      | 17, 16 => 1
      | 19, 20 => -1
      | 20, 19 => 1
      | 22, 23 => -1
      | 23, 22 => 1
      | _, _ => 0

theorem row_0 (k : Fin 24) : L ⟨0, by omega⟩ k = tabLdef ⟨0, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_1 (k : Fin 24) : L ⟨1, by omega⟩ k = tabLdef ⟨1, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_2 (k : Fin 24) : L ⟨2, by omega⟩ k = tabLdef ⟨2, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_3 (k : Fin 24) : L ⟨3, by omega⟩ k = tabLdef ⟨3, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_4 (k : Fin 24) : L ⟨4, by omega⟩ k = tabLdef ⟨4, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_5 (k : Fin 24) : L ⟨5, by omega⟩ k = tabLdef ⟨5, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_6 (k : Fin 24) : L ⟨6, by omega⟩ k = tabLdef ⟨6, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_7 (k : Fin 24) : L ⟨7, by omega⟩ k = tabLdef ⟨7, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_8 (k : Fin 24) : L ⟨8, by omega⟩ k = tabLdef ⟨8, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_9 (k : Fin 24) : L ⟨9, by omega⟩ k = tabLdef ⟨9, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_10 (k : Fin 24) : L ⟨10, by omega⟩ k = tabLdef ⟨10, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_11 (k : Fin 24) : L ⟨11, by omega⟩ k = tabLdef ⟨11, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_12 (k : Fin 24) : L ⟨12, by omega⟩ k = tabLdef ⟨12, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_13 (k : Fin 24) : L ⟨13, by omega⟩ k = tabLdef ⟨13, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_14 (k : Fin 24) : L ⟨14, by omega⟩ k = tabLdef ⟨14, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_15 (k : Fin 24) : L ⟨15, by omega⟩ k = tabLdef ⟨15, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_16 (k : Fin 24) : L ⟨16, by omega⟩ k = tabLdef ⟨16, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_17 (k : Fin 24) : L ⟨17, by omega⟩ k = tabLdef ⟨17, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_18 (k : Fin 24) : L ⟨18, by omega⟩ k = tabLdef ⟨18, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_19 (k : Fin 24) : L ⟨19, by omega⟩ k = tabLdef ⟨19, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_20 (k : Fin 24) : L ⟨20, by omega⟩ k = tabLdef ⟨20, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_21 (k : Fin 24) : L ⟨21, by omega⟩ k = tabLdef ⟨21, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_22 (k : Fin 24) : L ⟨22, by omega⟩ k = tabLdef ⟨22, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem row_23 (k : Fin 24) : L ⟨23, by omega⟩ k = tabLdef ⟨23, by omega⟩ k := by
  fin_cases k <;> simp [L, kr, slot, fibre, adT, Matrix.one_apply, tabLdef]

theorem literal_L_table :
    let tabL : Mat24 := fun i k =>
      match i.val, k.val with
      | 1, 2 => -1
      | 2, 1 => 1
      | 4, 5 => -1
      | 5, 4 => 1
      | 7, 8 => -1
      | 8, 7 => 1
      | 10, 11 => -1
      | 11, 10 => 1
      | 13, 14 => -1
      | 14, 13 => 1
      | 16, 17 => -1
      | 17, 16 => 1
      | 19, 20 => -1
      | 20, 19 => 1
      | 22, 23 => -1
      | 23, 22 => 1
      | _, _ => 0;
    L = tabL := by
  intro tabL
  ext i k
  fin_cases i
  · exact row_0 k
  · exact row_1 k
  · exact row_2 k
  · exact row_3 k
  · exact row_4 k
  · exact row_5 k
  · exact row_6 k
  · exact row_7 k
  · exact row_8 k
  · exact row_9 k
  · exact row_10 k
  · exact row_11 k
  · exact row_12 k
  · exact row_13 k
  · exact row_14 k
  · exact row_15 k
  · exact row_16 k
  · exact row_17 k
  · exact row_18 k
  · exact row_19 k
  · exact row_20 k
  · exact row_21 k
  · exact row_22 k
  · exact row_23 k

end CPhysLiteralMeridianLTable196

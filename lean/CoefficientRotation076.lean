/-
Packet 076, helper lane b: **the coefficient-rotation row infrastructure**.

`rowGen076` is the generic lambda-free eight-term slot expansion of a form action on a
lifted flat vector (the accepted packet 074 `rowLift074` technique, re-proved here because
`KWRows074` is not on this import chain).  `rowLit076_j` are its twenty-four literal
instantiations, obtained by definitional instantiation only (`exact`), so no matrix numeral
and no `formIdx` is ever simp-unfolded.  `UH076_row076` expands the frame rotation at a
slot through the accepted `U065` formula, and `ext076` is slot-wise extensionality on
`ValueVec` through the accepted 070 bijection.

Nothing here assumes a covariance law, a commutator, or any property of `K`, `M` or `R042`.
-/
import RotationInterface076

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace KWLaneB076

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

open KWDeriv075
open KWRot076

/-! ## 1. Slot application of the vector operations -/

theorem addApp076 (y z : ValueVec) (t : Slot) : (y + z) t = y t + z t := rfl

theorem smulApp076 (c : ℝ) (y : ValueVec) (t : Slot) : (c • y) t = c * y t := rfl

theorem negApp076 (y : ValueVec) (t : Slot) : (-y) t = -(y t) := rfl

/-- Slot-wise extensionality through the accepted 070 slot bijection. -/
theorem ext076 (y z : ValueVec) (H : ∀ j : Fin 24, y (slot070 j) = z (slot070 j)) : y = z := by
  funext s
  have hs := H (slotIdx070 s)
  rwa [slot070_slotIdx070] at hs

/-! ## 2. The generic lambda-free row expansion -/

/-- Eight-term expansion of a form action on a lifted flat vector, at an arbitrary slot. -/
theorem rowGen076 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) (t : Slot) :
    formAct M (lift073 x) t
      = M (formIdx (t.1, t.2.1)) (formIdx (0, 0)) * x (slotIdx070 (0, 0, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (0, 1)) * x (slotIdx070 (0, 1, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (0, 2)) * x (slotIdx070 (0, 2, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (0, 3)) * x (slotIdx070 (0, 3, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 0)) * x (slotIdx070 (1, 0, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 1)) * x (slotIdx070 (1, 1, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 2)) * x (slotIdx070 (1, 2, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 3)) * x (slotIdx070 (1, 3, t.2.2)) := by
  simp only [formAct_apply, lift073_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_four]
  ring

/-! ## 3. The twenty-four literal rows

`slot070 j` carries form index `j / 3` and Lie index `j % 3`, and
`slotIdx070 (a, b, k) = 3 * formIdx (a, b) + k`, so row `j` reads the eight flat entries
`j % 3, 3 + j % 3, ..., 21 + j % 3`.  Each statement is *definitionally* the generic lemma
at the literal slot, so each proof is a bare instantiation. -/
theorem rowLit076_0 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 0) = M 0 0 * x 0 + M 0 1 * x 3 + M 0 2 * x 6 + M 0 3 * x 9 + M 0 4 * x 12 + M 0 5 * x 15 + M 0 6 * x 18 + M 0 7 * x 21 :=
  rowGen076 M x (slot070 0)

theorem rowLit076_1 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 1) = M 0 0 * x 1 + M 0 1 * x 4 + M 0 2 * x 7 + M 0 3 * x 10 + M 0 4 * x 13 + M 0 5 * x 16 + M 0 6 * x 19 + M 0 7 * x 22 :=
  rowGen076 M x (slot070 1)

theorem rowLit076_2 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 2) = M 0 0 * x 2 + M 0 1 * x 5 + M 0 2 * x 8 + M 0 3 * x 11 + M 0 4 * x 14 + M 0 5 * x 17 + M 0 6 * x 20 + M 0 7 * x 23 :=
  rowGen076 M x (slot070 2)

theorem rowLit076_3 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 3) = M 1 0 * x 0 + M 1 1 * x 3 + M 1 2 * x 6 + M 1 3 * x 9 + M 1 4 * x 12 + M 1 5 * x 15 + M 1 6 * x 18 + M 1 7 * x 21 :=
  rowGen076 M x (slot070 3)

theorem rowLit076_4 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 4) = M 1 0 * x 1 + M 1 1 * x 4 + M 1 2 * x 7 + M 1 3 * x 10 + M 1 4 * x 13 + M 1 5 * x 16 + M 1 6 * x 19 + M 1 7 * x 22 :=
  rowGen076 M x (slot070 4)

theorem rowLit076_5 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 5) = M 1 0 * x 2 + M 1 1 * x 5 + M 1 2 * x 8 + M 1 3 * x 11 + M 1 4 * x 14 + M 1 5 * x 17 + M 1 6 * x 20 + M 1 7 * x 23 :=
  rowGen076 M x (slot070 5)

theorem rowLit076_6 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 6) = M 2 0 * x 0 + M 2 1 * x 3 + M 2 2 * x 6 + M 2 3 * x 9 + M 2 4 * x 12 + M 2 5 * x 15 + M 2 6 * x 18 + M 2 7 * x 21 :=
  rowGen076 M x (slot070 6)

theorem rowLit076_7 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 7) = M 2 0 * x 1 + M 2 1 * x 4 + M 2 2 * x 7 + M 2 3 * x 10 + M 2 4 * x 13 + M 2 5 * x 16 + M 2 6 * x 19 + M 2 7 * x 22 :=
  rowGen076 M x (slot070 7)

theorem rowLit076_8 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 8) = M 2 0 * x 2 + M 2 1 * x 5 + M 2 2 * x 8 + M 2 3 * x 11 + M 2 4 * x 14 + M 2 5 * x 17 + M 2 6 * x 20 + M 2 7 * x 23 :=
  rowGen076 M x (slot070 8)

theorem rowLit076_9 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 9) = M 3 0 * x 0 + M 3 1 * x 3 + M 3 2 * x 6 + M 3 3 * x 9 + M 3 4 * x 12 + M 3 5 * x 15 + M 3 6 * x 18 + M 3 7 * x 21 :=
  rowGen076 M x (slot070 9)

theorem rowLit076_10 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 10) = M 3 0 * x 1 + M 3 1 * x 4 + M 3 2 * x 7 + M 3 3 * x 10 + M 3 4 * x 13 + M 3 5 * x 16 + M 3 6 * x 19 + M 3 7 * x 22 :=
  rowGen076 M x (slot070 10)

theorem rowLit076_11 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 11) = M 3 0 * x 2 + M 3 1 * x 5 + M 3 2 * x 8 + M 3 3 * x 11 + M 3 4 * x 14 + M 3 5 * x 17 + M 3 6 * x 20 + M 3 7 * x 23 :=
  rowGen076 M x (slot070 11)

theorem rowLit076_12 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 12) = M 4 0 * x 0 + M 4 1 * x 3 + M 4 2 * x 6 + M 4 3 * x 9 + M 4 4 * x 12 + M 4 5 * x 15 + M 4 6 * x 18 + M 4 7 * x 21 :=
  rowGen076 M x (slot070 12)

theorem rowLit076_13 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 13) = M 4 0 * x 1 + M 4 1 * x 4 + M 4 2 * x 7 + M 4 3 * x 10 + M 4 4 * x 13 + M 4 5 * x 16 + M 4 6 * x 19 + M 4 7 * x 22 :=
  rowGen076 M x (slot070 13)

theorem rowLit076_14 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 14) = M 4 0 * x 2 + M 4 1 * x 5 + M 4 2 * x 8 + M 4 3 * x 11 + M 4 4 * x 14 + M 4 5 * x 17 + M 4 6 * x 20 + M 4 7 * x 23 :=
  rowGen076 M x (slot070 14)

theorem rowLit076_15 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 15) = M 5 0 * x 0 + M 5 1 * x 3 + M 5 2 * x 6 + M 5 3 * x 9 + M 5 4 * x 12 + M 5 5 * x 15 + M 5 6 * x 18 + M 5 7 * x 21 :=
  rowGen076 M x (slot070 15)

theorem rowLit076_16 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 16) = M 5 0 * x 1 + M 5 1 * x 4 + M 5 2 * x 7 + M 5 3 * x 10 + M 5 4 * x 13 + M 5 5 * x 16 + M 5 6 * x 19 + M 5 7 * x 22 :=
  rowGen076 M x (slot070 16)

theorem rowLit076_17 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 17) = M 5 0 * x 2 + M 5 1 * x 5 + M 5 2 * x 8 + M 5 3 * x 11 + M 5 4 * x 14 + M 5 5 * x 17 + M 5 6 * x 20 + M 5 7 * x 23 :=
  rowGen076 M x (slot070 17)

theorem rowLit076_18 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 18) = M 6 0 * x 0 + M 6 1 * x 3 + M 6 2 * x 6 + M 6 3 * x 9 + M 6 4 * x 12 + M 6 5 * x 15 + M 6 6 * x 18 + M 6 7 * x 21 :=
  rowGen076 M x (slot070 18)

theorem rowLit076_19 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 19) = M 6 0 * x 1 + M 6 1 * x 4 + M 6 2 * x 7 + M 6 3 * x 10 + M 6 4 * x 13 + M 6 5 * x 16 + M 6 6 * x 19 + M 6 7 * x 22 :=
  rowGen076 M x (slot070 19)

theorem rowLit076_20 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 20) = M 6 0 * x 2 + M 6 1 * x 5 + M 6 2 * x 8 + M 6 3 * x 11 + M 6 4 * x 14 + M 6 5 * x 17 + M 6 6 * x 20 + M 6 7 * x 23 :=
  rowGen076 M x (slot070 20)

theorem rowLit076_21 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 21) = M 7 0 * x 0 + M 7 1 * x 3 + M 7 2 * x 6 + M 7 3 * x 9 + M 7 4 * x 12 + M 7 5 * x 15 + M 7 6 * x 18 + M 7 7 * x 21 :=
  rowGen076 M x (slot070 21)

theorem rowLit076_22 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 22) = M 7 0 * x 1 + M 7 1 * x 4 + M 7 2 * x 7 + M 7 3 * x 10 + M 7 4 * x 13 + M 7 5 * x 16 + M 7 6 * x 19 + M 7 7 * x 22 :=
  rowGen076 M x (slot070 22)

theorem rowLit076_23 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 23) = M 7 0 * x 2 + M 7 1 * x 5 + M 7 2 * x 8 + M 7 3 * x 11 + M 7 4 * x 14 + M 7 5 * x 17 + M 7 6 * x 20 + M 7 7 * x 23 :=
  rowGen076 M x (slot070 23)

/-! ## 4. The frame rotation at a slot -/

/-- The accepted `U065` formula read at the `j`-th slot of an arbitrary `ValueVec`. -/
theorem UH076_row076 (φ : ℝ) (z : ValueVec) (j : Fin 24) :
    UH076 φ z (slot070 j)
      = z (slot070 j) + Real.sin φ * J065 (flat076 z) j
        + (1 - Real.cos φ) * J065 (J065 (flat076 z)) j := by
  rw [UH076_slot070]
  rfl

/-- `flat076` of a lifted form action, at a literal-free index. -/
theorem flat076_formAct076 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) (j : Fin 24) :
    flat076 (formAct M (lift073 x)) j = formAct M (lift073 x) (slot070 j) := rfl

/-! ## 5. The literal `J065` rows (form-index action of the mode-one generator)

`J065` moves only the form index: it sends form block `0 ← 7`, `3 ← -4`, `4 ← 3`,
`7 ← -0`, and kills blocks `1, 2, 5, 6`, uniformly in the Lie index. -/
theorem jRow076_0 (x : Fin 24 → ℝ) : J065 x 0 = x 21 := rfl
theorem jRow076_1 (x : Fin 24 → ℝ) : J065 x 1 = x 22 := rfl
theorem jRow076_2 (x : Fin 24 → ℝ) : J065 x 2 = x 23 := rfl
theorem jRow076_3 (x : Fin 24 → ℝ) : J065 x 3 = 0 := rfl
theorem jRow076_4 (x : Fin 24 → ℝ) : J065 x 4 = 0 := rfl
theorem jRow076_5 (x : Fin 24 → ℝ) : J065 x 5 = 0 := rfl
theorem jRow076_6 (x : Fin 24 → ℝ) : J065 x 6 = 0 := rfl
theorem jRow076_7 (x : Fin 24 → ℝ) : J065 x 7 = 0 := rfl
theorem jRow076_8 (x : Fin 24 → ℝ) : J065 x 8 = 0 := rfl
theorem jRow076_9 (x : Fin 24 → ℝ) : J065 x 9 = -x 12 := rfl
theorem jRow076_10 (x : Fin 24 → ℝ) : J065 x 10 = -x 13 := rfl
theorem jRow076_11 (x : Fin 24 → ℝ) : J065 x 11 = -x 14 := rfl
theorem jRow076_12 (x : Fin 24 → ℝ) : J065 x 12 = x 9 := rfl
theorem jRow076_13 (x : Fin 24 → ℝ) : J065 x 13 = x 10 := rfl
theorem jRow076_14 (x : Fin 24 → ℝ) : J065 x 14 = x 11 := rfl
theorem jRow076_15 (x : Fin 24 → ℝ) : J065 x 15 = 0 := rfl
theorem jRow076_16 (x : Fin 24 → ℝ) : J065 x 16 = 0 := rfl
theorem jRow076_17 (x : Fin 24 → ℝ) : J065 x 17 = 0 := rfl
theorem jRow076_18 (x : Fin 24 → ℝ) : J065 x 18 = 0 := rfl
theorem jRow076_19 (x : Fin 24 → ℝ) : J065 x 19 = 0 := rfl
theorem jRow076_20 (x : Fin 24 → ℝ) : J065 x 20 = 0 := rfl
theorem jRow076_21 (x : Fin 24 → ℝ) : J065 x 21 = -x 0 := rfl
theorem jRow076_22 (x : Fin 24 → ℝ) : J065 x 22 = -x 1 := rfl
theorem jRow076_23 (x : Fin 24 → ℝ) : J065 x 23 = -x 2 := rfl

/-! ## 6. `U065` at an index, and the literal `K`-rows

Each `K a` is a signed permutation table, so every row of `formAct (K a)` on a lifted flat
vector is a single signed entry.  The `show` step is a definitional restatement of the
generic row at literal matrix entries, so no matrix table is ever simp-unfolded. -/

theorem uRow076 (φ : ℝ) (y : Fin 24 → ℝ) (i : Fin 24) :
    U065 φ y i = y i + Real.sin φ * J065 y i + (1 - Real.cos φ) * J065 (J065 y) i := rfl

theorem kRow076_0_0 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 0) = x 3 := by
  rw [rowLit076_0]
  show (0 : ℝ) * x 0 + (1 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_0_1 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 1) = x 4 := by
  rw [rowLit076_1]
  show (0 : ℝ) * x 1 + (1 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_0_2 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 2) = x 5 := by
  rw [rowLit076_2]
  show (0 : ℝ) * x 2 + (1 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_0_3 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 3) = -x 0 := by
  rw [rowLit076_3]
  show (-1 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_0_4 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 4) = -x 1 := by
  rw [rowLit076_4]
  show (-1 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_0_5 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 5) = -x 2 := by
  rw [rowLit076_5]
  show (-1 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_0_6 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 6) = -x 21 := by
  rw [rowLit076_6]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (-1 : ℝ) * x 21 = _
  ring

theorem kRow076_0_7 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 7) = -x 22 := by
  rw [rowLit076_7]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (-1 : ℝ) * x 22 = _
  ring

theorem kRow076_0_8 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 8) = -x 23 := by
  rw [rowLit076_8]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (-1 : ℝ) * x 23 = _
  ring

theorem kRow076_0_9 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 9) = x 18 := by
  rw [rowLit076_9]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (1 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_0_10 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 10) = x 19 := by
  rw [rowLit076_10]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (1 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_0_11 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 11) = x 20 := by
  rw [rowLit076_11]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (1 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_0_12 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 12) = x 15 := by
  rw [rowLit076_12]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (1 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_0_13 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 13) = x 16 := by
  rw [rowLit076_13]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (1 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_0_14 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 14) = x 17 := by
  rw [rowLit076_14]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (1 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_0_15 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 15) = -x 12 := by
  rw [rowLit076_15]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (-1 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_0_16 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 16) = -x 13 := by
  rw [rowLit076_16]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (-1 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_0_17 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 17) = -x 14 := by
  rw [rowLit076_17]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (-1 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_0_18 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 18) = -x 9 := by
  rw [rowLit076_18]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (-1 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_0_19 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 19) = -x 10 := by
  rw [rowLit076_19]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (-1 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_0_20 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 20) = -x 11 := by
  rw [rowLit076_20]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (-1 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_0_21 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 21) = x 6 := by
  rw [rowLit076_21]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (1 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_0_22 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 22) = x 7 := by
  rw [rowLit076_22]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (1 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_0_23 (x : Fin 24 → ℝ) :
    formAct (K 0) (lift073 x) (slot070 23) = x 8 := by
  rw [rowLit076_23]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (1 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_1_0 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 0) = x 6 := by
  rw [rowLit076_0]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (1 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_1_1 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 1) = x 7 := by
  rw [rowLit076_1]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (1 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_1_2 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 2) = x 8 := by
  rw [rowLit076_2]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (1 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_1_3 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 3) = x 21 := by
  rw [rowLit076_3]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (1 : ℝ) * x 21 = _
  ring

theorem kRow076_1_4 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 4) = x 22 := by
  rw [rowLit076_4]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (1 : ℝ) * x 22 = _
  ring

theorem kRow076_1_5 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 5) = x 23 := by
  rw [rowLit076_5]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (1 : ℝ) * x 23 = _
  ring

theorem kRow076_1_6 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 6) = -x 0 := by
  rw [rowLit076_6]
  show (-1 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_1_7 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 7) = -x 1 := by
  rw [rowLit076_7]
  show (-1 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_1_8 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 8) = -x 2 := by
  rw [rowLit076_8]
  show (-1 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_1_9 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 9) = -x 15 := by
  rw [rowLit076_9]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (-1 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_1_10 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 10) = -x 16 := by
  rw [rowLit076_10]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (-1 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_1_11 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 11) = -x 17 := by
  rw [rowLit076_11]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (-1 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_1_12 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 12) = x 18 := by
  rw [rowLit076_12]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (1 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_1_13 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 13) = x 19 := by
  rw [rowLit076_13]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (1 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_1_14 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 14) = x 20 := by
  rw [rowLit076_14]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (1 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_1_15 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 15) = x 9 := by
  rw [rowLit076_15]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (1 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_1_16 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 16) = x 10 := by
  rw [rowLit076_16]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (1 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_1_17 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 17) = x 11 := by
  rw [rowLit076_17]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (1 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_1_18 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 18) = -x 12 := by
  rw [rowLit076_18]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (-1 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_1_19 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 19) = -x 13 := by
  rw [rowLit076_19]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (-1 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_1_20 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 20) = -x 14 := by
  rw [rowLit076_20]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (-1 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_1_21 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 21) = -x 3 := by
  rw [rowLit076_21]
  show (0 : ℝ) * x 0 + (-1 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_1_22 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 22) = -x 4 := by
  rw [rowLit076_22]
  show (0 : ℝ) * x 1 + (-1 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_1_23 (x : Fin 24 → ℝ) :
    formAct (K 1) (lift073 x) (slot070 23) = -x 5 := by
  rw [rowLit076_23]
  show (0 : ℝ) * x 2 + (-1 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_2_0 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 0) = x 9 := by
  rw [rowLit076_0]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (1 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_2_1 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 1) = x 10 := by
  rw [rowLit076_1]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (1 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_2_2 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 2) = x 11 := by
  rw [rowLit076_2]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (1 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_2_3 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 3) = -x 18 := by
  rw [rowLit076_3]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (-1 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_2_4 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 4) = -x 19 := by
  rw [rowLit076_4]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (-1 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_2_5 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 5) = -x 20 := by
  rw [rowLit076_5]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (-1 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_2_6 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 6) = x 15 := by
  rw [rowLit076_6]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (1 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_2_7 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 7) = x 16 := by
  rw [rowLit076_7]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (1 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_2_8 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 8) = x 17 := by
  rw [rowLit076_8]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (1 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_2_9 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 9) = -x 0 := by
  rw [rowLit076_9]
  show (-1 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_2_10 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 10) = -x 1 := by
  rw [rowLit076_10]
  show (-1 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_2_11 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 11) = -x 2 := by
  rw [rowLit076_11]
  show (-1 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_2_12 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 12) = x 21 := by
  rw [rowLit076_12]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (1 : ℝ) * x 21 = _
  ring

theorem kRow076_2_13 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 13) = x 22 := by
  rw [rowLit076_13]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (1 : ℝ) * x 22 = _
  ring

theorem kRow076_2_14 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 14) = x 23 := by
  rw [rowLit076_14]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (1 : ℝ) * x 23 = _
  ring

theorem kRow076_2_15 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 15) = -x 6 := by
  rw [rowLit076_15]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (-1 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_2_16 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 16) = -x 7 := by
  rw [rowLit076_16]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (-1 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_2_17 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 17) = -x 8 := by
  rw [rowLit076_17]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (-1 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_2_18 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 18) = x 3 := by
  rw [rowLit076_18]
  show (0 : ℝ) * x 0 + (1 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_2_19 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 19) = x 4 := by
  rw [rowLit076_19]
  show (0 : ℝ) * x 1 + (1 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_2_20 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 20) = x 5 := by
  rw [rowLit076_20]
  show (0 : ℝ) * x 2 + (1 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem kRow076_2_21 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 21) = -x 12 := by
  rw [rowLit076_21]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (-1 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem kRow076_2_22 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 22) = -x 13 := by
  rw [rowLit076_22]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (-1 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem kRow076_2_23 (x : Fin 24 → ℝ) :
    formAct (K 2) (lift073 x) (slot070 23) = -x 14 := by
  rw [rowLit076_23]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (-1 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring


/-! ## 7. The twenty-four scalar rows of each frame relation -/

theorem fzRow076_0 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 0)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 0) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_1 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 1)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 1) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_2 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 2)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 2) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_3 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 3)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 3) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 0)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_4 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 4)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 4) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 1)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_5 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 5)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 5) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 2)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_6 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 6)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 6) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 21)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_7 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 7)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 7) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 22)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_8 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 8)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 8) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 23)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_9 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 9)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 9) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_10 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 10)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 10) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_11 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 11)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 11) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_12 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 12)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 12) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_13 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 13)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 13) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_14 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 14)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 14) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_15 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 15)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 15) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 12)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_16 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 16)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 16) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 13)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_17 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 17)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 17) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 14)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_18 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 18)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 18) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 9)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_19 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 19)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 19) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 10)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_20 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 20)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 20) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 11)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_21 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 21)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 21) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_22 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 22)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 22) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem fzRow076_23 (φ : ℝ) (y : Fin 24 → ℝ) :
    (Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 23)
      = UH076 φ (formAct (K 0) (lift073 y)) (slot070 23) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_0 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 0)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 0) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_1 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 1)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 1) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_2 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 2)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 2) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_3 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 3)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 3) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (y 21) * Real.sin_sq_add_cos_sq φ

theorem foRow076_4 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 4)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 4) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (y 22) * Real.sin_sq_add_cos_sq φ

theorem foRow076_5 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 5)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 5) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (y 23) * Real.sin_sq_add_cos_sq φ

theorem foRow076_6 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 6)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 6) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 0)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_7 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 7)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 7) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 1)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_8 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 8)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 8) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 2)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_9 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 9)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 9) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_10 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 10)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 10) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_11 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 11)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 11) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_12 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 12)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 12) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_13 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 13)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 13) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_14 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 14)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 14) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_15 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 15)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 15) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (y 9) * Real.sin_sq_add_cos_sq φ

theorem foRow076_16 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 16)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 16) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (y 10) * Real.sin_sq_add_cos_sq φ

theorem foRow076_17 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 17)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 17) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (y 11) * Real.sin_sq_add_cos_sq φ

theorem foRow076_18 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 18)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 18) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 12)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_19 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 19)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 19) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 13)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_20 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 20)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 20) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((-y 14)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_21 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 21)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 21) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_22 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 22)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 22) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem foRow076_23 (φ : ℝ) (y : Fin 24 → ℝ) :
    ((-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))) (slot070 23)
      = UH076 φ (formAct (K 1) (lift073 y)) (slot070 23) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination ((0 : ℝ)) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_0 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 0)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 0) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_1 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 1)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 1) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_2 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 2)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 2) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_3 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 3)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 3) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_4 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 4)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 4) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_5 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 5)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 5) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_6 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 6)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 6) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_7 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 7)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 7) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_8 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 8)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 8) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_9 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 9)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 9) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_10 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 10)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 10) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_11 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 11)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 11) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_12 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 12)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 12) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_13 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 13)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 13) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_14 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 14)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 14) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_15 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 15)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 15) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_16 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 16)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 16) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_17 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 17)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 17) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_18 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 18)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 18) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_19 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 19)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 19) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_20 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 20)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 20) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_21 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 21)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 21) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_22 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 22)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 22) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ

theorem ftRow076_23 (φ : ℝ) (y : Fin 24 → ℝ) :
    (formAct (K 2) (UH076 φ (lift073 y))) (slot070 23)
      = UH076 φ (formAct (K 2) (lift073 y)) (slot070 23) := by
  rw [UH076_lift073]
  simp only [addApp076, smulApp076, negApp076, UH076_row076, flat076_formAct076, uRow076,
    kRow076_0_0, kRow076_0_1, kRow076_0_2, kRow076_0_3, kRow076_0_4, kRow076_0_5, kRow076_0_6, kRow076_0_7, kRow076_0_8, kRow076_0_9, kRow076_0_10, kRow076_0_11, kRow076_0_12, kRow076_0_13, kRow076_0_14, kRow076_0_15, kRow076_0_16, kRow076_0_17, kRow076_0_18, kRow076_0_19, kRow076_0_20, kRow076_0_21, kRow076_0_22, kRow076_0_23, kRow076_1_0, kRow076_1_1, kRow076_1_2, kRow076_1_3, kRow076_1_4, kRow076_1_5, kRow076_1_6, kRow076_1_7, kRow076_1_8, kRow076_1_9, kRow076_1_10, kRow076_1_11, kRow076_1_12, kRow076_1_13, kRow076_1_14, kRow076_1_15, kRow076_1_16, kRow076_1_17, kRow076_1_18, kRow076_1_19, kRow076_1_20, kRow076_1_21, kRow076_1_22, kRow076_1_23, kRow076_2_0, kRow076_2_1, kRow076_2_2, kRow076_2_3, kRow076_2_4, kRow076_2_5, kRow076_2_6, kRow076_2_7, kRow076_2_8, kRow076_2_9, kRow076_2_10, kRow076_2_11, kRow076_2_12, kRow076_2_13, kRow076_2_14, kRow076_2_15, kRow076_2_16, kRow076_2_17, kRow076_2_18, kRow076_2_19, kRow076_2_20, kRow076_2_21, kRow076_2_22, kRow076_2_23,
    jRow076_0, jRow076_1, jRow076_2, jRow076_3, jRow076_4, jRow076_5, jRow076_6, jRow076_7, jRow076_8, jRow076_9, jRow076_10, jRow076_11, jRow076_12, jRow076_13, jRow076_14, jRow076_15, jRow076_16, jRow076_17, jRow076_18, jRow076_19, jRow076_20, jRow076_21, jRow076_22, jRow076_23]
  all_goals linear_combination (0 : ℝ) * Real.sin_sq_add_cos_sq φ


/-! ## 8. The three frame relations -/

theorem K_frame_zero_flat (φ : ℝ) (y : Fin 24 → ℝ) :
    Real.cos φ • formAct (K 0) (UH076 φ (lift073 y))
      + Real.sin φ • formAct (K 1) (UH076 φ (lift073 y))
      = UH076 φ (formAct (K 0) (lift073 y)) := by
  refine ext076 _ _ ?_
  intro j
  fin_cases j
  · exact fzRow076_0 φ y
  · exact fzRow076_1 φ y
  · exact fzRow076_2 φ y
  · exact fzRow076_3 φ y
  · exact fzRow076_4 φ y
  · exact fzRow076_5 φ y
  · exact fzRow076_6 φ y
  · exact fzRow076_7 φ y
  · exact fzRow076_8 φ y
  · exact fzRow076_9 φ y
  · exact fzRow076_10 φ y
  · exact fzRow076_11 φ y
  · exact fzRow076_12 φ y
  · exact fzRow076_13 φ y
  · exact fzRow076_14 φ y
  · exact fzRow076_15 φ y
  · exact fzRow076_16 φ y
  · exact fzRow076_17 φ y
  · exact fzRow076_18 φ y
  · exact fzRow076_19 φ y
  · exact fzRow076_20 φ y
  · exact fzRow076_21 φ y
  · exact fzRow076_22 φ y
  · exact fzRow076_23 φ y

theorem K_frame_zero (φ : ℝ) (x : ValueVec) :
    Real.cos φ • formAct (K 0) (UH076 φ x)
      + Real.sin φ • formAct (K 1) (UH076 φ x)
      = UH076 φ (formAct (K 0) x) := by
  have hx := K_frame_zero_flat φ (flat076 x)
  rwa [lift073_flat076] at hx

theorem K_frame_one_flat (φ : ℝ) (y : Fin 24 → ℝ) :
    (-Real.sin φ) • formAct (K 0) (UH076 φ (lift073 y))
      + Real.cos φ • formAct (K 1) (UH076 φ (lift073 y))
      = UH076 φ (formAct (K 1) (lift073 y)) := by
  refine ext076 _ _ ?_
  intro j
  fin_cases j
  · exact foRow076_0 φ y
  · exact foRow076_1 φ y
  · exact foRow076_2 φ y
  · exact foRow076_3 φ y
  · exact foRow076_4 φ y
  · exact foRow076_5 φ y
  · exact foRow076_6 φ y
  · exact foRow076_7 φ y
  · exact foRow076_8 φ y
  · exact foRow076_9 φ y
  · exact foRow076_10 φ y
  · exact foRow076_11 φ y
  · exact foRow076_12 φ y
  · exact foRow076_13 φ y
  · exact foRow076_14 φ y
  · exact foRow076_15 φ y
  · exact foRow076_16 φ y
  · exact foRow076_17 φ y
  · exact foRow076_18 φ y
  · exact foRow076_19 φ y
  · exact foRow076_20 φ y
  · exact foRow076_21 φ y
  · exact foRow076_22 φ y
  · exact foRow076_23 φ y

theorem K_frame_one (φ : ℝ) (x : ValueVec) :
    (-Real.sin φ) • formAct (K 0) (UH076 φ x)
      + Real.cos φ • formAct (K 1) (UH076 φ x)
      = UH076 φ (formAct (K 1) x) := by
  have hx := K_frame_one_flat φ (flat076 x)
  rwa [lift073_flat076] at hx

theorem K_frame_two_flat (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (K 2) (UH076 φ (lift073 y))
      = UH076 φ (formAct (K 2) (lift073 y)) := by
  refine ext076 _ _ ?_
  intro j
  fin_cases j
  · exact ftRow076_0 φ y
  · exact ftRow076_1 φ y
  · exact ftRow076_2 φ y
  · exact ftRow076_3 φ y
  · exact ftRow076_4 φ y
  · exact ftRow076_5 φ y
  · exact ftRow076_6 φ y
  · exact ftRow076_7 φ y
  · exact ftRow076_8 φ y
  · exact ftRow076_9 φ y
  · exact ftRow076_10 φ y
  · exact ftRow076_11 φ y
  · exact ftRow076_12 φ y
  · exact ftRow076_13 φ y
  · exact ftRow076_14 φ y
  · exact ftRow076_15 φ y
  · exact ftRow076_16 φ y
  · exact ftRow076_17 φ y
  · exact ftRow076_18 φ y
  · exact ftRow076_19 φ y
  · exact ftRow076_20 φ y
  · exact ftRow076_21 φ y
  · exact ftRow076_22 φ y
  · exact ftRow076_23 φ y

theorem K_frame_two (φ : ℝ) (x : ValueVec) :
    formAct (K 2) (UH076 φ x)
      = UH076 φ (formAct (K 2) x) := by
  have hx := K_frame_two_flat φ (flat076 x)
  rwa [lift073_flat076] at hx

/-! ## 9. Linearity of the frame rotation, and the `gammaFiber` covariance -/

theorem J065_add076 (a b : Fin 24 → ℝ) :
    J065 (fun j => a j + b j) = fun j => J065 a j + J065 b j := by
  funext c
  fin_cases c <;> simp [J065] <;> ring

theorem J065_smul076 (t : ℝ) (a : Fin 24 → ℝ) :
    J065 (fun j => t * a j) = fun j => t * J065 a j := by
  funext c
  fin_cases c <;> simp [J065] <;> ring

theorem U065_add076 (φ : ℝ) (a b : Fin 24 → ℝ) :
    U065 φ (fun j => a j + b j) = fun j => U065 φ a j + U065 φ b j := by
  funext i
  simp only [U065, J065_add076]
  ring

theorem U065_smul076 (φ t : ℝ) (a : Fin 24 → ℝ) :
    U065 φ (fun j => t * a j) = fun j => t * U065 φ a j := by
  funext i
  simp only [U065, J065_smul076]
  ring

theorem UH076_add076 (φ : ℝ) (u v : ValueVec) :
    UH076 φ (u + v) = UH076 φ u + UH076 φ v := by
  show lift073 (U065 φ (flat076 (u + v)))
      = lift073 (U065 φ (flat076 u)) + lift073 (U065 φ (flat076 v))
  have hf : flat076 (u + v) = fun j => flat076 u j + flat076 v j := rfl
  rw [hf, U065_add076, lift073_add]

theorem UH076_smul076 (φ t : ℝ) (u : ValueVec) :
    UH076 φ (t • u) = t • UH076 φ u := by
  show lift073 (U065 φ (flat076 (t • u))) = t • lift073 (U065 φ (flat076 u))
  have hf : flat076 (t • u) = fun j => t * flat076 u j := rfl
  rw [hf, U065_smul076, lift073_smul]

/-- **The `gammaFiber` covariance at the actual rotated sphere point.**  Proved from the
three frame relations and the literal coordinates of `nrot076`; no new table computation. -/
theorem gamma_cov076 (h φ : ℝ) (x : ValueVec) :
    gammaFiber (nrot076 h φ) (UH076 φ x)
      = UH076 φ (gammaFiber (n073 h (s075 h)) x) := by
  have h0 := K_frame_zero φ x
  have h2 := K_frame_two φ x
  simp only [gammaFiber, Fin.sum_univ_three, UH076_add076, UH076_smul076,
    nrot076_zero, nrot076_one, nrot076_two, n073_zero, n073_one, n073_two,
    zero_smul, add_zero]
  rw [← h0, ← h2]
  simp only [smul_add, smul_smul, mul_comm]


/-! ## 10. NOT PROVED HERE -- `M_cov076` and `R042_cov076` remain OPEN

PROVED unconditionally above, universally in `φ : ℝ` and in `x : ValueVec`, with no
hypothesis, no `sorry` and no new axiom: `K_frame_zero`, `K_frame_one`, `K_frame_two`
(section 8) and `gamma_cov076` (section 9).

The two remaining packet targets are NOT proved, NOT assumed, NOT axiomatised and are used
nowhere above.  Their verbatim statements are:

```
theorem M_cov076 {h : ℝ} (φ : ℝ) (x : ValueVec) :
    KWSingular035.M (nrot076 h φ) (UH076 φ x) = UH076 φ (KWSingular035.M (n073 h (s075 h)) x)

theorem R042_cov076 {h : ℝ} (φ : ℝ) (x : ValueVec) :
    KWFull042.R042 (nrot076 h φ) (UH076 φ x) = UH076 φ (KWFull042.R042 (n073 h (s075 h)) x)
```

### What remains

Neither was attempted.  `rowGen076` expands only a `formAct` on a lifted flat vector, so it
covers the Clifford part of `KWSingular035.M` but not the `lieAct` bracket blocks; the packet
074 companion expansion `rowLie074` (`formAct M (lieAct φ (lift073 x)) t`, eight bracket
terms) is the missing generic row lemma, and it is not on this import chain, so it would have
to be re-proved here exactly as `rowGen076` was.  `KWFull042.R042` additionally needs row
expansions for its two bounded blocks (`seedA`, `seedPhiReg`).

Note that both statements are covariances over the SAME rotation `UH076` whose linearity is
now available (`UH076_add076`, `UH076_smul076`), and whose action on the form index is the
`8 x 8` rotation described in section 9; what is missing is purely the row-level expansion of
`M` and `R042`, not any further fact about `UH076`.
-/

end KWLaneB076

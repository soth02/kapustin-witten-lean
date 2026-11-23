import ActualRotation076
import RotatedChain076
import RowsInterface074

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWLaneB077

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWSingular035B KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWPole066 KWGlobal067
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

open KWDeriv075 KWRot076 KWModeRot076 KWRows074

/-! ## 1. Slot application, extensionality, and the two generic row expansions -/

theorem addApp077 (y z : ValueVec) (t : Slot) : (y + z) t = y t + z t := rfl
theorem smulApp077 (c : ℝ) (y : ValueVec) (t : Slot) : (c • y) t = c * y t := rfl
theorem subApp077 (y z : ValueVec) (t : Slot) : (y - z) t = y t - z t := rfl
theorem negApp077 (y : ValueVec) (t : Slot) : (-y) t = -(y t) := rfl
theorem zeroApp077 (t : Slot) : (0 : ValueVec) t = 0 := rfl

theorem ext077 (y z : ValueVec) (H : ∀ j : Fin 24, y (slot070 j) = z (slot070 j)) : y = z := by
  funext s
  have hs := H (slotIdx070 s)
  rwa [slot070_slotIdx070] at hs

theorem flatApp077 (z : ValueVec) (j : Fin 24) : flat076 z j = z (slot070 j) := rfl

theorem UH077_row (φ : ℝ) (z : ValueVec) (j : Fin 24) :
    UH076 φ z (slot070 j)
      = z (slot070 j) + Real.sin φ * J065 (flat076 z) j
        + (1 - Real.cos φ) * J065 (J065 (flat076 z)) j := by
  rw [UH076_slot070]
  rfl

theorem uRow077 (φ : ℝ) (y : Fin 24 → ℝ) (i : Fin 24) :
    U065 φ y i = y i + Real.sin φ * J065 y i + (1 - Real.cos φ) * J065 (J065 y) i := rfl

theorem lieApp077 (c : Fin 3 → ℝ) (x : Fin 24 → ℝ) (t : Slot) :
    lieAct c (lift073 x) t
      = KWStaticKWAlgebra.bracket c (fun k => x (slotIdx070 (t.1, t.2.1, k))) t.2.2 := by
  simp only [lieAct_apply, lift073_apply]

/-! ## 2. The literal `J065` rows (accepted 076 values, all `rfl`) -/

theorem jRow077_0 (x : Fin 24 → ℝ) : J065 x 0 = x 21 := rfl
theorem jRow077_1 (x : Fin 24 → ℝ) : J065 x 1 = x 22 := rfl
theorem jRow077_2 (x : Fin 24 → ℝ) : J065 x 2 = x 23 := rfl
theorem jRow077_3 (x : Fin 24 → ℝ) : J065 x 3 = 0 := rfl
theorem jRow077_4 (x : Fin 24 → ℝ) : J065 x 4 = 0 := rfl
theorem jRow077_5 (x : Fin 24 → ℝ) : J065 x 5 = 0 := rfl
theorem jRow077_6 (x : Fin 24 → ℝ) : J065 x 6 = 0 := rfl
theorem jRow077_7 (x : Fin 24 → ℝ) : J065 x 7 = 0 := rfl
theorem jRow077_8 (x : Fin 24 → ℝ) : J065 x 8 = 0 := rfl
theorem jRow077_9 (x : Fin 24 → ℝ) : J065 x 9 = -x 12 := rfl
theorem jRow077_10 (x : Fin 24 → ℝ) : J065 x 10 = -x 13 := rfl
theorem jRow077_11 (x : Fin 24 → ℝ) : J065 x 11 = -x 14 := rfl
theorem jRow077_12 (x : Fin 24 → ℝ) : J065 x 12 = x 9 := rfl
theorem jRow077_13 (x : Fin 24 → ℝ) : J065 x 13 = x 10 := rfl
theorem jRow077_14 (x : Fin 24 → ℝ) : J065 x 14 = x 11 := rfl
theorem jRow077_15 (x : Fin 24 → ℝ) : J065 x 15 = 0 := rfl
theorem jRow077_16 (x : Fin 24 → ℝ) : J065 x 16 = 0 := rfl
theorem jRow077_17 (x : Fin 24 → ℝ) : J065 x 17 = 0 := rfl
theorem jRow077_18 (x : Fin 24 → ℝ) : J065 x 18 = 0 := rfl
theorem jRow077_19 (x : Fin 24 → ℝ) : J065 x 19 = 0 := rfl
theorem jRow077_20 (x : Fin 24 → ℝ) : J065 x 20 = 0 := rfl
theorem jRow077_21 (x : Fin 24 → ℝ) : J065 x 21 = -x 0 := rfl
theorem jRow077_22 (x : Fin 24 → ℝ) : J065 x 22 = -x 1 := rfl
theorem jRow077_23 (x : Fin 24 → ℝ) : J065 x 23 = -x 2 := rfl

/-! ## 3. Literal instantiations of the accepted 074 generic form row -/

theorem rowLit077_0 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 0) = M 0 0 * x 0 + M 0 1 * x 3 + M 0 2 * x 6 + M 0 3 * x 9 + M 0 4 * x 12 + M 0 5 * x 15 + M 0 6 * x 18 + M 0 7 * x 21 :=
  KWRows074.rowLift074 M x (slot070 0)

theorem rowLit077_1 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 1) = M 0 0 * x 1 + M 0 1 * x 4 + M 0 2 * x 7 + M 0 3 * x 10 + M 0 4 * x 13 + M 0 5 * x 16 + M 0 6 * x 19 + M 0 7 * x 22 :=
  KWRows074.rowLift074 M x (slot070 1)

theorem rowLit077_2 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 2) = M 0 0 * x 2 + M 0 1 * x 5 + M 0 2 * x 8 + M 0 3 * x 11 + M 0 4 * x 14 + M 0 5 * x 17 + M 0 6 * x 20 + M 0 7 * x 23 :=
  KWRows074.rowLift074 M x (slot070 2)

theorem rowLit077_3 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 3) = M 1 0 * x 0 + M 1 1 * x 3 + M 1 2 * x 6 + M 1 3 * x 9 + M 1 4 * x 12 + M 1 5 * x 15 + M 1 6 * x 18 + M 1 7 * x 21 :=
  KWRows074.rowLift074 M x (slot070 3)

theorem rowLit077_4 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 4) = M 1 0 * x 1 + M 1 1 * x 4 + M 1 2 * x 7 + M 1 3 * x 10 + M 1 4 * x 13 + M 1 5 * x 16 + M 1 6 * x 19 + M 1 7 * x 22 :=
  KWRows074.rowLift074 M x (slot070 4)

theorem rowLit077_5 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 5) = M 1 0 * x 2 + M 1 1 * x 5 + M 1 2 * x 8 + M 1 3 * x 11 + M 1 4 * x 14 + M 1 5 * x 17 + M 1 6 * x 20 + M 1 7 * x 23 :=
  KWRows074.rowLift074 M x (slot070 5)

theorem rowLit077_6 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 6) = M 2 0 * x 0 + M 2 1 * x 3 + M 2 2 * x 6 + M 2 3 * x 9 + M 2 4 * x 12 + M 2 5 * x 15 + M 2 6 * x 18 + M 2 7 * x 21 :=
  KWRows074.rowLift074 M x (slot070 6)

theorem rowLit077_7 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 7) = M 2 0 * x 1 + M 2 1 * x 4 + M 2 2 * x 7 + M 2 3 * x 10 + M 2 4 * x 13 + M 2 5 * x 16 + M 2 6 * x 19 + M 2 7 * x 22 :=
  KWRows074.rowLift074 M x (slot070 7)

theorem rowLit077_8 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 8) = M 2 0 * x 2 + M 2 1 * x 5 + M 2 2 * x 8 + M 2 3 * x 11 + M 2 4 * x 14 + M 2 5 * x 17 + M 2 6 * x 20 + M 2 7 * x 23 :=
  KWRows074.rowLift074 M x (slot070 8)

theorem rowLit077_9 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 9) = M 3 0 * x 0 + M 3 1 * x 3 + M 3 2 * x 6 + M 3 3 * x 9 + M 3 4 * x 12 + M 3 5 * x 15 + M 3 6 * x 18 + M 3 7 * x 21 :=
  KWRows074.rowLift074 M x (slot070 9)

theorem rowLit077_10 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 10) = M 3 0 * x 1 + M 3 1 * x 4 + M 3 2 * x 7 + M 3 3 * x 10 + M 3 4 * x 13 + M 3 5 * x 16 + M 3 6 * x 19 + M 3 7 * x 22 :=
  KWRows074.rowLift074 M x (slot070 10)

theorem rowLit077_11 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 11) = M 3 0 * x 2 + M 3 1 * x 5 + M 3 2 * x 8 + M 3 3 * x 11 + M 3 4 * x 14 + M 3 5 * x 17 + M 3 6 * x 20 + M 3 7 * x 23 :=
  KWRows074.rowLift074 M x (slot070 11)

theorem rowLit077_12 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 12) = M 4 0 * x 0 + M 4 1 * x 3 + M 4 2 * x 6 + M 4 3 * x 9 + M 4 4 * x 12 + M 4 5 * x 15 + M 4 6 * x 18 + M 4 7 * x 21 :=
  KWRows074.rowLift074 M x (slot070 12)

theorem rowLit077_13 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 13) = M 4 0 * x 1 + M 4 1 * x 4 + M 4 2 * x 7 + M 4 3 * x 10 + M 4 4 * x 13 + M 4 5 * x 16 + M 4 6 * x 19 + M 4 7 * x 22 :=
  KWRows074.rowLift074 M x (slot070 13)

theorem rowLit077_14 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 14) = M 4 0 * x 2 + M 4 1 * x 5 + M 4 2 * x 8 + M 4 3 * x 11 + M 4 4 * x 14 + M 4 5 * x 17 + M 4 6 * x 20 + M 4 7 * x 23 :=
  KWRows074.rowLift074 M x (slot070 14)

theorem rowLit077_15 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 15) = M 5 0 * x 0 + M 5 1 * x 3 + M 5 2 * x 6 + M 5 3 * x 9 + M 5 4 * x 12 + M 5 5 * x 15 + M 5 6 * x 18 + M 5 7 * x 21 :=
  KWRows074.rowLift074 M x (slot070 15)

theorem rowLit077_16 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 16) = M 5 0 * x 1 + M 5 1 * x 4 + M 5 2 * x 7 + M 5 3 * x 10 + M 5 4 * x 13 + M 5 5 * x 16 + M 5 6 * x 19 + M 5 7 * x 22 :=
  KWRows074.rowLift074 M x (slot070 16)

theorem rowLit077_17 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 17) = M 5 0 * x 2 + M 5 1 * x 5 + M 5 2 * x 8 + M 5 3 * x 11 + M 5 4 * x 14 + M 5 5 * x 17 + M 5 6 * x 20 + M 5 7 * x 23 :=
  KWRows074.rowLift074 M x (slot070 17)

theorem rowLit077_18 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 18) = M 6 0 * x 0 + M 6 1 * x 3 + M 6 2 * x 6 + M 6 3 * x 9 + M 6 4 * x 12 + M 6 5 * x 15 + M 6 6 * x 18 + M 6 7 * x 21 :=
  KWRows074.rowLift074 M x (slot070 18)

theorem rowLit077_19 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 19) = M 6 0 * x 1 + M 6 1 * x 4 + M 6 2 * x 7 + M 6 3 * x 10 + M 6 4 * x 13 + M 6 5 * x 16 + M 6 6 * x 19 + M 6 7 * x 22 :=
  KWRows074.rowLift074 M x (slot070 19)

theorem rowLit077_20 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 20) = M 6 0 * x 2 + M 6 1 * x 5 + M 6 2 * x 8 + M 6 3 * x 11 + M 6 4 * x 14 + M 6 5 * x 17 + M 6 6 * x 20 + M 6 7 * x 23 :=
  KWRows074.rowLift074 M x (slot070 20)

theorem rowLit077_21 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 21) = M 7 0 * x 0 + M 7 1 * x 3 + M 7 2 * x 6 + M 7 3 * x 9 + M 7 4 * x 12 + M 7 5 * x 15 + M 7 6 * x 18 + M 7 7 * x 21 :=
  KWRows074.rowLift074 M x (slot070 21)

theorem rowLit077_22 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 22) = M 7 0 * x 1 + M 7 1 * x 4 + M 7 2 * x 7 + M 7 3 * x 10 + M 7 4 * x 13 + M 7 5 * x 16 + M 7 6 * x 19 + M 7 7 * x 22 :=
  KWRows074.rowLift074 M x (slot070 22)

theorem rowLit077_23 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) :
    formAct M (lift073 x) (slot070 23) = M 7 0 * x 2 + M 7 1 * x 5 + M 7 2 * x 8 + M 7 3 * x 11 + M 7 4 * x 14 + M 7 5 * x 17 + M 7 6 * x 20 + M 7 7 * x 23 :=
  KWRows074.rowLift074 M x (slot070 23)

/-! ## 4. The literal `N 0` rows -/

theorem nRow077_0 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 0) = x 12 := by
  rw [rowLit077_0]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (1 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem nRow077_1 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 1) = x 13 := by
  rw [rowLit077_1]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (1 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem nRow077_2 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 2) = x 14 := by
  rw [rowLit077_2]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (1 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem nRow077_3 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 3) = -x 15 := by
  rw [rowLit077_3]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (-1 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem nRow077_4 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 4) = -x 16 := by
  rw [rowLit077_4]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (-1 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem nRow077_5 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 5) = -x 17 := by
  rw [rowLit077_5]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (-1 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem nRow077_6 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 6) = -x 18 := by
  rw [rowLit077_6]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (-1 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem nRow077_7 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 7) = -x 19 := by
  rw [rowLit077_7]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (-1 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem nRow077_8 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 8) = -x 20 := by
  rw [rowLit077_8]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (-1 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem nRow077_9 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 9) = -x 21 := by
  rw [rowLit077_9]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (-1 : ℝ) * x 21 = _
  ring

theorem nRow077_10 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 10) = -x 22 := by
  rw [rowLit077_10]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (-1 : ℝ) * x 22 = _
  ring

theorem nRow077_11 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 11) = -x 23 := by
  rw [rowLit077_11]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (-1 : ℝ) * x 23 = _
  ring

theorem nRow077_12 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 12) = -x 0 := by
  rw [rowLit077_12]
  show (-1 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem nRow077_13 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 13) = -x 1 := by
  rw [rowLit077_13]
  show (-1 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem nRow077_14 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 14) = -x 2 := by
  rw [rowLit077_14]
  show (-1 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem nRow077_15 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 15) = x 3 := by
  rw [rowLit077_15]
  show (0 : ℝ) * x 0 + (1 : ℝ) * x 3 + (0 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem nRow077_16 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 16) = x 4 := by
  rw [rowLit077_16]
  show (0 : ℝ) * x 1 + (1 : ℝ) * x 4 + (0 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem nRow077_17 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 17) = x 5 := by
  rw [rowLit077_17]
  show (0 : ℝ) * x 2 + (1 : ℝ) * x 5 + (0 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem nRow077_18 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 18) = x 6 := by
  rw [rowLit077_18]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (1 : ℝ) * x 6 + (0 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem nRow077_19 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 19) = x 7 := by
  rw [rowLit077_19]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (1 : ℝ) * x 7 + (0 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem nRow077_20 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 20) = x 8 := by
  rw [rowLit077_20]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (1 : ℝ) * x 8 + (0 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

theorem nRow077_21 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 21) = x 9 := by
  rw [rowLit077_21]
  show (0 : ℝ) * x 0 + (0 : ℝ) * x 3 + (0 : ℝ) * x 6 + (1 : ℝ) * x 9 + (0 : ℝ) * x 12 + (0 : ℝ) * x 15 + (0 : ℝ) * x 18 + (0 : ℝ) * x 21 = _
  ring

theorem nRow077_22 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 22) = x 10 := by
  rw [rowLit077_22]
  show (0 : ℝ) * x 1 + (0 : ℝ) * x 4 + (0 : ℝ) * x 7 + (1 : ℝ) * x 10 + (0 : ℝ) * x 13 + (0 : ℝ) * x 16 + (0 : ℝ) * x 19 + (0 : ℝ) * x 22 = _
  ring

theorem nRow077_23 (x : Fin 24 → ℝ) :
    formAct (N 0) (lift073 x) (slot070 23) = x 11 := by
  rw [rowLit077_23]
  show (0 : ℝ) * x 2 + (0 : ℝ) * x 5 + (0 : ℝ) * x 8 + (1 : ℝ) * x 11 + (0 : ℝ) * x 14 + (0 : ℝ) * x 17 + (0 : ℝ) * x 20 + (0 : ℝ) * x 23 = _
  ring

/-! ## 5. The literal `lieAct ![1,0,0]` rows (bracket = cross product) -/

theorem lieRow077_0 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 0) = 0 := by
  rw [lieApp077]
  show (0 : ℝ) * x 2 - (0 : ℝ) * x 1 = _
  ring

theorem lieRow077_1 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 1) = -x 2 := by
  rw [lieApp077]
  show (0 : ℝ) * x 0 - (1 : ℝ) * x 2 = _
  ring

theorem lieRow077_2 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 2) = x 1 := by
  rw [lieApp077]
  show (1 : ℝ) * x 1 - (0 : ℝ) * x 0 = _
  ring

theorem lieRow077_3 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 3) = 0 := by
  rw [lieApp077]
  show (0 : ℝ) * x 5 - (0 : ℝ) * x 4 = _
  ring

theorem lieRow077_4 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 4) = -x 5 := by
  rw [lieApp077]
  show (0 : ℝ) * x 3 - (1 : ℝ) * x 5 = _
  ring

theorem lieRow077_5 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 5) = x 4 := by
  rw [lieApp077]
  show (1 : ℝ) * x 4 - (0 : ℝ) * x 3 = _
  ring

theorem lieRow077_6 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 6) = 0 := by
  rw [lieApp077]
  show (0 : ℝ) * x 8 - (0 : ℝ) * x 7 = _
  ring

theorem lieRow077_7 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 7) = -x 8 := by
  rw [lieApp077]
  show (0 : ℝ) * x 6 - (1 : ℝ) * x 8 = _
  ring

theorem lieRow077_8 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 8) = x 7 := by
  rw [lieApp077]
  show (1 : ℝ) * x 7 - (0 : ℝ) * x 6 = _
  ring

theorem lieRow077_9 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 9) = 0 := by
  rw [lieApp077]
  show (0 : ℝ) * x 11 - (0 : ℝ) * x 10 = _
  ring

theorem lieRow077_10 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 10) = -x 11 := by
  rw [lieApp077]
  show (0 : ℝ) * x 9 - (1 : ℝ) * x 11 = _
  ring

theorem lieRow077_11 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 11) = x 10 := by
  rw [lieApp077]
  show (1 : ℝ) * x 10 - (0 : ℝ) * x 9 = _
  ring

theorem lieRow077_12 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 12) = 0 := by
  rw [lieApp077]
  show (0 : ℝ) * x 14 - (0 : ℝ) * x 13 = _
  ring

theorem lieRow077_13 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 13) = -x 14 := by
  rw [lieApp077]
  show (0 : ℝ) * x 12 - (1 : ℝ) * x 14 = _
  ring

theorem lieRow077_14 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 14) = x 13 := by
  rw [lieApp077]
  show (1 : ℝ) * x 13 - (0 : ℝ) * x 12 = _
  ring

theorem lieRow077_15 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 15) = 0 := by
  rw [lieApp077]
  show (0 : ℝ) * x 17 - (0 : ℝ) * x 16 = _
  ring

theorem lieRow077_16 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 16) = -x 17 := by
  rw [lieApp077]
  show (0 : ℝ) * x 15 - (1 : ℝ) * x 17 = _
  ring

theorem lieRow077_17 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 17) = x 16 := by
  rw [lieApp077]
  show (1 : ℝ) * x 16 - (0 : ℝ) * x 15 = _
  ring

theorem lieRow077_18 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 18) = 0 := by
  rw [lieApp077]
  show (0 : ℝ) * x 20 - (0 : ℝ) * x 19 = _
  ring

theorem lieRow077_19 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 19) = -x 20 := by
  rw [lieApp077]
  show (0 : ℝ) * x 18 - (1 : ℝ) * x 20 = _
  ring

theorem lieRow077_20 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 20) = x 19 := by
  rw [lieApp077]
  show (1 : ℝ) * x 19 - (0 : ℝ) * x 18 = _
  ring

theorem lieRow077_21 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 21) = 0 := by
  rw [lieApp077]
  show (0 : ℝ) * x 23 - (0 : ℝ) * x 22 = _
  ring

theorem lieRow077_22 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 22) = -x 23 := by
  rw [lieApp077]
  show (0 : ℝ) * x 21 - (1 : ℝ) * x 23 = _
  ring

theorem lieRow077_23 (x : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (lift073 x) (slot070 23) = x 22 := by
  rw [lieApp077]
  show (1 : ℝ) * x 22 - (0 : ℝ) * x 21 = _
  ring

/-! ## 6. B2 rows: the `N 0` frame relation -/

theorem nfRow077_0 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 0)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 0) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_1 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 1)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 1) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_2 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 2)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 2) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_3 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 3)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 3) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_4 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 4)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 4) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_5 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 5)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 5) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_6 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 6)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 6) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_7 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 7)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 7) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_8 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 8)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 8) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_9 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 9)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 9) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_10 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 10)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 10) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_11 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 11)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 11) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_12 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 12)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 12) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_13 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 13)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 13) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_14 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 14)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 14) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_15 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 15)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 15) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_16 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 16)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 16) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_17 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 17)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 17) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_18 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 18)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 18) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_19 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 19)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 19) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_20 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 20)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 20) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_21 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 21)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 21) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_22 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 22)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 22) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem nfRow077_23 (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) (slot070 23)
      = UH076 φ (formAct (N 0) (lift073 y)) (slot070 23) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, nRow077_0, nRow077_1, nRow077_2, nRow077_3, nRow077_4, nRow077_5, nRow077_6, nRow077_7, nRow077_8, nRow077_9, nRow077_10, nRow077_11, nRow077_12, nRow077_13, nRow077_14, nRow077_15, nRow077_16, nRow077_17, nRow077_18, nRow077_19, nRow077_20, nRow077_21, nRow077_22, nRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

/-! ## 7. B1 rows: the Lie contraction commutes with the frame rotation -/

theorem lfRow077_0 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 0)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 0) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_1 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 1)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 1) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_2 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 2)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 2) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_3 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 3)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 3) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_4 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 4)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 4) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_5 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 5)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 5) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_6 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 6)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 6) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_7 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 7)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 7) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_8 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 8)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 8) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_9 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 9)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 9) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_10 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 10)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 10) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_11 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 11)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 11) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_12 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 12)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 12) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_13 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 13)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 13) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_14 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 14)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 14) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_15 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 15)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 15) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_16 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 16)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 16) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_17 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 17)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 17) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_18 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 18)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 18) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_19 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 19)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 19) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_20 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 20)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 20) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_21 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 21)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 21) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_22 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 22)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 22) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

theorem lfRow077_23 (φ : ℝ) (y : Fin 24 → ℝ) :
    lieAct ![1, 0, 0] (UH076 φ (lift073 y)) (slot070 23)
      = UH076 φ (lieAct ![1, 0, 0] (lift073 y)) (slot070 23) := by
  rw [UH076_lift073]
  simp only [UH077_row, flatApp077, uRow077, lieRow077_0, lieRow077_1, lieRow077_2, lieRow077_3, lieRow077_4, lieRow077_5, lieRow077_6, lieRow077_7, lieRow077_8, lieRow077_9, lieRow077_10, lieRow077_11, lieRow077_12, lieRow077_13, lieRow077_14, lieRow077_15, lieRow077_16, lieRow077_17, lieRow077_18, lieRow077_19, lieRow077_20, lieRow077_21, lieRow077_22, lieRow077_23, jRow077_0, jRow077_1, jRow077_2, jRow077_3, jRow077_4, jRow077_5, jRow077_6, jRow077_7, jRow077_8, jRow077_9, jRow077_10, jRow077_11, jRow077_12, jRow077_13, jRow077_14, jRow077_15, jRow077_16, jRow077_17, jRow077_18, jRow077_19, jRow077_20, jRow077_21, jRow077_22, jRow077_23]
  all_goals ring

/-! ## 8. The two frame relations, flat and on `ValueVec` -/

theorem N_frame_zero_flat (φ : ℝ) (y : Fin 24 → ℝ) :
    formAct (N 0) (UH076 φ (lift073 y)) = UH076 φ (formAct (N 0) (lift073 y)) := by
  refine ext077 _ _ ?_
  intro j
  fin_cases j
  · exact nfRow077_0 φ y
  · exact nfRow077_1 φ y
  · exact nfRow077_2 φ y
  · exact nfRow077_3 φ y
  · exact nfRow077_4 φ y
  · exact nfRow077_5 φ y
  · exact nfRow077_6 φ y
  · exact nfRow077_7 φ y
  · exact nfRow077_8 φ y
  · exact nfRow077_9 φ y
  · exact nfRow077_10 φ y
  · exact nfRow077_11 φ y
  · exact nfRow077_12 φ y
  · exact nfRow077_13 φ y
  · exact nfRow077_14 φ y
  · exact nfRow077_15 φ y
  · exact nfRow077_16 φ y
  · exact nfRow077_17 φ y
  · exact nfRow077_18 φ y
  · exact nfRow077_19 φ y
  · exact nfRow077_20 φ y
  · exact nfRow077_21 φ y
  · exact nfRow077_22 φ y
  · exact nfRow077_23 φ y

theorem N_frame_zero (φ : ℝ) (x : ValueVec) :
    formAct (N 0) (UH076 φ x) = UH076 φ (formAct (N 0) x) := by
  have hx := N_frame_zero_flat φ (flat076 x)
  rwa [lift073_flat076] at hx

theorem L042_frame_flat (φ : ℝ) (y : Fin 24 → ℝ) :
    L042 (UH076 φ (lift073 y)) = UH076 φ (L042 (lift073 y)) := by
  show lieAct ![1, 0, 0] (UH076 φ (lift073 y)) = UH076 φ (lieAct ![1, 0, 0] (lift073 y))
  refine ext077 _ _ ?_
  intro j
  fin_cases j
  · exact lfRow077_0 φ y
  · exact lfRow077_1 φ y
  · exact lfRow077_2 φ y
  · exact lfRow077_3 φ y
  · exact lfRow077_4 φ y
  · exact lfRow077_5 φ y
  · exact lfRow077_6 φ y
  · exact lfRow077_7 φ y
  · exact lfRow077_8 φ y
  · exact lfRow077_9 φ y
  · exact lfRow077_10 φ y
  · exact lfRow077_11 φ y
  · exact lfRow077_12 φ y
  · exact lfRow077_13 φ y
  · exact lfRow077_14 φ y
  · exact lfRow077_15 φ y
  · exact lfRow077_16 φ y
  · exact lfRow077_17 φ y
  · exact lfRow077_18 φ y
  · exact lfRow077_19 φ y
  · exact lfRow077_20 φ y
  · exact lfRow077_21 φ y
  · exact lfRow077_22 φ y
  · exact lfRow077_23 φ y

theorem L042_frame (φ : ℝ) (x : ValueVec) :
    L042 (UH076 φ x) = UH076 φ (L042 x) := by
  have hx := L042_frame_flat φ (flat076 x)
  rwa [lift073_flat076] at hx

/-! ## 9. The regular-block covariance -/

theorem R042_cov077 (h φ : ℝ) (x : ValueVec) :
    R042 (nrot076 h φ) (UH076 φ x) = UH076 φ (R042 (n073 h (s075 h)) x) := by
  have hL := L042_frame φ x
  have hN := N_frame_zero φ (L042 x)
  have hK := KWLaneB076.K_frame_one φ (L042 x)
  simp only [KWFull042.R042_expand, hL, nrot076_zero, nrot076_one, nrot076_two,
    n073_zero, n073_one, n073_two, sub_eq_add_neg, ← neg_smul,
    KWLaneB076.UH076_add076, KWLaneB076.UH076_smul076, ← hN, ← hK]
  refine ext077 _ _ ?_
  intro j
  simp only [addApp077, smulApp077, negApp077, subApp077]
  ring

theorem liftFlat077 (z : ValueVec) : z = lift073 (flat076 z) := (lift073_flat076 z).symm


/-! ## 10. Discriminating controls (PI-003/022)

Both controls are LITERAL COEFFICIENT statements, derived on paper first, not norms.

*Control 1* replaces the frame rotation `UH076 φ` by the identity in the `N 0` clause `B2`
at the quarter turn `φ = π/2`.  On paper the residual is `J065 + J065²` read at slot 12:
`w 9 = -y 21` and `w 12 = -y 0`, so the identity-substituted difference is `y 21 - y 0`,
a nonzero linear form -- the substitution is detected in a literal coefficient, not a norm.

*Control 2* isolates the `N 0` (spatial connection) contribution to `R042` at slot 13.
Row `4` of `N0` is `-e₀` and the Lie contraction sends slot `1` to `-y 2`, so the whole
`N 0` clause contributes exactly `h * y 2` there: dropping the `N 0` term from `R042`
changes that literal coefficient whenever `h * y 2 ≠ 0`. -/

theorem control_drop_UH077 (y : Fin 24 → ℝ) :
    formAct (N 0) (lift073 y) (slot070 12)
        - UH076 (Real.pi / 2) (formAct (N 0) (lift073 y)) (slot070 12)
      = y 21 - y 0 := by
  simp only [UH077_row, flatApp077, nRow077_12, nRow077_9, Real.sin_pi_div_two,
    Real.cos_pi_div_two, jRow077_12, jRow077_9]
  ring

theorem control_drop_UH_nonzero077 :
    formAct (N 0) (lift073 (fun j => if j = 0 then (1 : ℝ) else 0)) (slot070 12)
        - UH076 (Real.pi / 2)
            (formAct (N 0) (lift073 (fun j => if j = 0 then (1 : ℝ) else 0))) (slot070 12)
      = -1 := by
  rw [control_drop_UH077]
  norm_num
  decide

theorem nlRow077_13 (y : Fin 24 → ℝ) :
    formAct (N 0) (L042 (lift073 y)) (slot070 13) = y 2 := by
  rw [liftFlat077 (L042 (lift073 y)), nRow077_13, flatApp077]
  show -(lieAct ![1, 0, 0] (lift073 y) (slot070 1)) = y 2
  rw [lieRow077_1]
  ring

theorem control_N0_term077 (h : ℝ) (y : Fin 24 → ℝ) :
    R042 (n073 h (s075 h)) (lift073 y) (slot070 13)
        - (-((s075 h) • formAct (K 1) (L042 (lift073 y)))) (slot070 13)
      = h * y 2 := by
  simp only [KWFull042.R042_expand, n073_zero, n073_one, n073_two, zero_smul,
    addApp077, smulApp077, subApp077, negApp077, zeroApp077, nlRow077_13]
  ring

theorem control_N0_term_nonzero077 :
    R042 (n073 1 (s075 1)) (lift073 (fun j => if j = 2 then (1 : ℝ) else 0)) (slot070 13)
        - (-((s075 1) • formAct (K 1) (L042 (lift073 (fun j => if j = 2 then (1 : ℝ) else 0)))))
            (slot070 13)
      = 1 := by
  rw [control_N0_term077]
  norm_num


end KWLaneB077

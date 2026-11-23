import CPhysLow074PhysicalResidual238Core
import CPhysLow074Mode2Rows00_01Clearing240
import CPhysLow074Mode2Rows02_03Clearing240
import CPhysLow074Mode2Rows04_05Clearing240
import CPhysLow074Mode2Rows06_07Clearing240
import CPhysLow074Mode2Rows08_09Clearing240
import CPhysLow074Mode2Rows10_11Clearing240
import CPhysLow074Mode2Rows12_13Clearing240
import CPhysLow074Mode2Rows14_15Clearing240
import CPhysLow074Mode2Rows16_17Clearing240
import CPhysLow074Mode2Rows18_19Clearing240
import CPhysLow074Mode2Rows20_21Clearing240
import CPhysLow074Mode2Rows22_23Clearing240
import CPhysLow074Mode3Rows00_01Clearing240
import CPhysLow074Mode3Rows02_03Clearing240
import CPhysLow074Mode3Rows04_05Clearing240
import CPhysLow074Mode3Rows06_07Clearing240
import CPhysLow074Mode3Rows08_09Clearing240
import CPhysLow074Mode3Rows10_11Clearing240
import CPhysLow074Mode3Rows12_13Clearing240
import CPhysLow074Mode3Rows14_15Clearing240
import CPhysLow074Mode3Rows16_17Clearing240
import CPhysLow074Mode3Rows18_19Clearing240
import CPhysLow074Mode3Rows20_21Clearing240
import CPhysLow074Mode3Rows22_23Clearing240
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074PhysicalResidual238
theorem row_2_00 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=0 ∨ i.val=24) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows00_01Clearing240.literal_low074_mode_2_row_00 z hz0 hz1 i j hi
theorem row_2_01 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=1 ∨ i.val=25) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows00_01Clearing240.literal_low074_mode_2_row_01 z hz0 hz1 i j hi
theorem row_2_02 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=2 ∨ i.val=26) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows02_03Clearing240.literal_low074_mode_2_row_02 z hz0 hz1 i j hi
theorem row_2_03 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=3 ∨ i.val=27) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows02_03Clearing240.literal_low074_mode_2_row_03 z hz0 hz1 i j hi
theorem row_2_04 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=4 ∨ i.val=28) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows04_05Clearing240.literal_low074_mode_2_row_04 z hz0 hz1 i j hi
theorem row_2_05 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=5 ∨ i.val=29) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows04_05Clearing240.literal_low074_mode_2_row_05 z hz0 hz1 i j hi
theorem row_2_06 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=6 ∨ i.val=30) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows06_07Clearing240.literal_low074_mode_2_row_06 z hz0 hz1 i j hi
theorem row_2_07 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=7 ∨ i.val=31) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows06_07Clearing240.literal_low074_mode_2_row_07 z hz0 hz1 i j hi
theorem row_2_08 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=8 ∨ i.val=32) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows08_09Clearing240.literal_low074_mode_2_row_08 z hz0 hz1 i j hi
theorem row_2_09 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=9 ∨ i.val=33) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows08_09Clearing240.literal_low074_mode_2_row_09 z hz0 hz1 i j hi
theorem row_2_10 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=10 ∨ i.val=34) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows10_11Clearing240.literal_low074_mode_2_row_10 z hz0 hz1 i j hi
theorem row_2_11 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=11 ∨ i.val=35) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows10_11Clearing240.literal_low074_mode_2_row_11 z hz0 hz1 i j hi
theorem row_2_12 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=12 ∨ i.val=36) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows12_13Clearing240.literal_low074_mode_2_row_12 z hz0 hz1 i j hi
theorem row_2_13 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=13 ∨ i.val=37) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows12_13Clearing240.literal_low074_mode_2_row_13 z hz0 hz1 i j hi
theorem row_2_14 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=14 ∨ i.val=38) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows14_15Clearing240.literal_low074_mode_2_row_14 z hz0 hz1 i j hi
theorem row_2_15 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=15 ∨ i.val=39) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows14_15Clearing240.literal_low074_mode_2_row_15 z hz0 hz1 i j hi
theorem row_2_16 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=16 ∨ i.val=40) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows16_17Clearing240.literal_low074_mode_2_row_16 z hz0 hz1 i j hi
theorem row_2_17 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=17 ∨ i.val=41) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows16_17Clearing240.literal_low074_mode_2_row_17 z hz0 hz1 i j hi
theorem row_2_18 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=18 ∨ i.val=42) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows18_19Clearing240.literal_low074_mode_2_row_18 z hz0 hz1 i j hi
theorem row_2_19 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=19 ∨ i.val=43) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows18_19Clearing240.literal_low074_mode_2_row_19 z hz0 hz1 i j hi
theorem row_2_21 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=21 ∨ i.val=45) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows20_21Clearing240.literal_low074_mode_2_row_21 z hz0 hz1 i j hi
theorem row_2_20 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=20 ∨ i.val=44) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows20_21Clearing240.literal_low074_mode_2_row_20 z hz0 hz1 i j hi
theorem row_2_22 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=22 ∨ i.val=46) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows22_23Clearing240.literal_low074_mode_2_row_22 z hz0 hz1 i j hi
theorem row_2_23 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=23 ∨ i.val=47) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j :=
  CPhysLow074Mode2Rows22_23Clearing240.literal_low074_mode_2_row_23 z hz0 hz1 i j hi
theorem row_3_00 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=0 ∨ i.val=24) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows00_01Clearing240.literal_low074_mode_3_row_00 z hz0 hz1 i j hi
theorem row_3_01 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=1 ∨ i.val=25) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows00_01Clearing240.literal_low074_mode_3_row_01 z hz0 hz1 i j hi
theorem row_3_02 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=2 ∨ i.val=26) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows02_03Clearing240.literal_low074_mode_3_row_02 z hz0 hz1 i j hi
theorem row_3_03 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=3 ∨ i.val=27) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows02_03Clearing240.literal_low074_mode_3_row_03 z hz0 hz1 i j hi
theorem row_3_04 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=4 ∨ i.val=28) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows04_05Clearing240.literal_low074_mode_3_row_04 z hz0 hz1 i j hi
theorem row_3_05 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=5 ∨ i.val=29) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows04_05Clearing240.literal_low074_mode_3_row_05 z hz0 hz1 i j hi
theorem row_3_06 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=6 ∨ i.val=30) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows06_07Clearing240.literal_low074_mode_3_row_06 z hz0 hz1 i j hi
theorem row_3_07 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=7 ∨ i.val=31) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows06_07Clearing240.literal_low074_mode_3_row_07 z hz0 hz1 i j hi
theorem row_3_08 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=8 ∨ i.val=32) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows08_09Clearing240.literal_low074_mode_3_row_08 z hz0 hz1 i j hi
theorem row_3_09 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=9 ∨ i.val=33) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows08_09Clearing240.literal_low074_mode_3_row_09 z hz0 hz1 i j hi
theorem row_3_10 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=10 ∨ i.val=34) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows10_11Clearing240.literal_low074_mode_3_row_10 z hz0 hz1 i j hi
theorem row_3_11 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=11 ∨ i.val=35) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows10_11Clearing240.literal_low074_mode_3_row_11 z hz0 hz1 i j hi
theorem row_3_12 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=12 ∨ i.val=36) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows12_13Clearing240.literal_low074_mode_3_row_12 z hz0 hz1 i j hi
theorem row_3_13 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=13 ∨ i.val=37) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows12_13Clearing240.literal_low074_mode_3_row_13 z hz0 hz1 i j hi
theorem row_3_14 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=14 ∨ i.val=38) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows14_15Clearing240.literal_low074_mode_3_row_14 z hz0 hz1 i j hi
theorem row_3_15 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=15 ∨ i.val=39) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows14_15Clearing240.literal_low074_mode_3_row_15 z hz0 hz1 i j hi
theorem row_3_16 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=16 ∨ i.val=40) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows16_17Clearing240.literal_low074_mode_3_row_16 z hz0 hz1 i j hi
theorem row_3_17 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=17 ∨ i.val=41) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows16_17Clearing240.literal_low074_mode_3_row_17 z hz0 hz1 i j hi
theorem row_3_18 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=18 ∨ i.val=42) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows18_19Clearing240.literal_low074_mode_3_row_18 z hz0 hz1 i j hi
theorem row_3_19 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=19 ∨ i.val=43) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows18_19Clearing240.literal_low074_mode_3_row_19 z hz0 hz1 i j hi
theorem row_3_21 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=21 ∨ i.val=45) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows20_21Clearing240.literal_low074_mode_3_row_21 z hz0 hz1 i j hi
theorem row_3_20 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=20 ∨ i.val=44) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows20_21Clearing240.literal_low074_mode_3_row_20 z hz0 hz1 i j hi
theorem row_3_22 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=22 ∨ i.val=46) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows22_23Clearing240.literal_low074_mode_3_row_22 z hz0 hz1 i j hi
theorem row_3_23 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val=23 ∨ i.val=47) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j :=
  CPhysLow074Mode3Rows22_23Clearing240.literal_low074_mode_3_row_23 z hz0 hz1 i j hi
theorem full_rows_2 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) :
    Q 2 z i j = scale z * realify (E 2 (H z)) i j := by
  match i with
  | ⟨0, hi⟩ => exact row_2_00 z hz0 hz1 ⟨0, hi⟩ j (Or.inl rfl)
  | ⟨1, hi⟩ => exact row_2_01 z hz0 hz1 ⟨1, hi⟩ j (Or.inl rfl)
  | ⟨2, hi⟩ => exact row_2_02 z hz0 hz1 ⟨2, hi⟩ j (Or.inl rfl)
  | ⟨3, hi⟩ => exact row_2_03 z hz0 hz1 ⟨3, hi⟩ j (Or.inl rfl)
  | ⟨4, hi⟩ => exact row_2_04 z hz0 hz1 ⟨4, hi⟩ j (Or.inl rfl)
  | ⟨5, hi⟩ => exact row_2_05 z hz0 hz1 ⟨5, hi⟩ j (Or.inl rfl)
  | ⟨6, hi⟩ => exact row_2_06 z hz0 hz1 ⟨6, hi⟩ j (Or.inl rfl)
  | ⟨7, hi⟩ => exact row_2_07 z hz0 hz1 ⟨7, hi⟩ j (Or.inl rfl)
  | ⟨8, hi⟩ => exact row_2_08 z hz0 hz1 ⟨8, hi⟩ j (Or.inl rfl)
  | ⟨9, hi⟩ => exact row_2_09 z hz0 hz1 ⟨9, hi⟩ j (Or.inl rfl)
  | ⟨10, hi⟩ => exact row_2_10 z hz0 hz1 ⟨10, hi⟩ j (Or.inl rfl)
  | ⟨11, hi⟩ => exact row_2_11 z hz0 hz1 ⟨11, hi⟩ j (Or.inl rfl)
  | ⟨12, hi⟩ => exact row_2_12 z hz0 hz1 ⟨12, hi⟩ j (Or.inl rfl)
  | ⟨13, hi⟩ => exact row_2_13 z hz0 hz1 ⟨13, hi⟩ j (Or.inl rfl)
  | ⟨14, hi⟩ => exact row_2_14 z hz0 hz1 ⟨14, hi⟩ j (Or.inl rfl)
  | ⟨15, hi⟩ => exact row_2_15 z hz0 hz1 ⟨15, hi⟩ j (Or.inl rfl)
  | ⟨16, hi⟩ => exact row_2_16 z hz0 hz1 ⟨16, hi⟩ j (Or.inl rfl)
  | ⟨17, hi⟩ => exact row_2_17 z hz0 hz1 ⟨17, hi⟩ j (Or.inl rfl)
  | ⟨18, hi⟩ => exact row_2_18 z hz0 hz1 ⟨18, hi⟩ j (Or.inl rfl)
  | ⟨19, hi⟩ => exact row_2_19 z hz0 hz1 ⟨19, hi⟩ j (Or.inl rfl)
  | ⟨20, hi⟩ => exact row_2_20 z hz0 hz1 ⟨20, hi⟩ j (Or.inl rfl)
  | ⟨21, hi⟩ => exact row_2_21 z hz0 hz1 ⟨21, hi⟩ j (Or.inl rfl)
  | ⟨22, hi⟩ => exact row_2_22 z hz0 hz1 ⟨22, hi⟩ j (Or.inl rfl)
  | ⟨23, hi⟩ => exact row_2_23 z hz0 hz1 ⟨23, hi⟩ j (Or.inl rfl)
  | ⟨24, hi⟩ => exact row_2_00 z hz0 hz1 ⟨24, hi⟩ j (Or.inr rfl)
  | ⟨25, hi⟩ => exact row_2_01 z hz0 hz1 ⟨25, hi⟩ j (Or.inr rfl)
  | ⟨26, hi⟩ => exact row_2_02 z hz0 hz1 ⟨26, hi⟩ j (Or.inr rfl)
  | ⟨27, hi⟩ => exact row_2_03 z hz0 hz1 ⟨27, hi⟩ j (Or.inr rfl)
  | ⟨28, hi⟩ => exact row_2_04 z hz0 hz1 ⟨28, hi⟩ j (Or.inr rfl)
  | ⟨29, hi⟩ => exact row_2_05 z hz0 hz1 ⟨29, hi⟩ j (Or.inr rfl)
  | ⟨30, hi⟩ => exact row_2_06 z hz0 hz1 ⟨30, hi⟩ j (Or.inr rfl)
  | ⟨31, hi⟩ => exact row_2_07 z hz0 hz1 ⟨31, hi⟩ j (Or.inr rfl)
  | ⟨32, hi⟩ => exact row_2_08 z hz0 hz1 ⟨32, hi⟩ j (Or.inr rfl)
  | ⟨33, hi⟩ => exact row_2_09 z hz0 hz1 ⟨33, hi⟩ j (Or.inr rfl)
  | ⟨34, hi⟩ => exact row_2_10 z hz0 hz1 ⟨34, hi⟩ j (Or.inr rfl)
  | ⟨35, hi⟩ => exact row_2_11 z hz0 hz1 ⟨35, hi⟩ j (Or.inr rfl)
  | ⟨36, hi⟩ => exact row_2_12 z hz0 hz1 ⟨36, hi⟩ j (Or.inr rfl)
  | ⟨37, hi⟩ => exact row_2_13 z hz0 hz1 ⟨37, hi⟩ j (Or.inr rfl)
  | ⟨38, hi⟩ => exact row_2_14 z hz0 hz1 ⟨38, hi⟩ j (Or.inr rfl)
  | ⟨39, hi⟩ => exact row_2_15 z hz0 hz1 ⟨39, hi⟩ j (Or.inr rfl)
  | ⟨40, hi⟩ => exact row_2_16 z hz0 hz1 ⟨40, hi⟩ j (Or.inr rfl)
  | ⟨41, hi⟩ => exact row_2_17 z hz0 hz1 ⟨41, hi⟩ j (Or.inr rfl)
  | ⟨42, hi⟩ => exact row_2_18 z hz0 hz1 ⟨42, hi⟩ j (Or.inr rfl)
  | ⟨43, hi⟩ => exact row_2_19 z hz0 hz1 ⟨43, hi⟩ j (Or.inr rfl)
  | ⟨44, hi⟩ => exact row_2_20 z hz0 hz1 ⟨44, hi⟩ j (Or.inr rfl)
  | ⟨45, hi⟩ => exact row_2_21 z hz0 hz1 ⟨45, hi⟩ j (Or.inr rfl)
  | ⟨46, hi⟩ => exact row_2_22 z hz0 hz1 ⟨46, hi⟩ j (Or.inr rfl)
  | ⟨47, hi⟩ => exact row_2_23 z hz0 hz1 ⟨47, hi⟩ j (Or.inr rfl)
  | ⟨k+48, hi⟩ => exact absurd hi (by omega)
theorem full_rows_3 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) :
    Q 3 z i j = scale z * realify (E 3 (H z)) i j := by
  match i with
  | ⟨0, hi⟩ => exact row_3_00 z hz0 hz1 ⟨0, hi⟩ j (Or.inl rfl)
  | ⟨1, hi⟩ => exact row_3_01 z hz0 hz1 ⟨1, hi⟩ j (Or.inl rfl)
  | ⟨2, hi⟩ => exact row_3_02 z hz0 hz1 ⟨2, hi⟩ j (Or.inl rfl)
  | ⟨3, hi⟩ => exact row_3_03 z hz0 hz1 ⟨3, hi⟩ j (Or.inl rfl)
  | ⟨4, hi⟩ => exact row_3_04 z hz0 hz1 ⟨4, hi⟩ j (Or.inl rfl)
  | ⟨5, hi⟩ => exact row_3_05 z hz0 hz1 ⟨5, hi⟩ j (Or.inl rfl)
  | ⟨6, hi⟩ => exact row_3_06 z hz0 hz1 ⟨6, hi⟩ j (Or.inl rfl)
  | ⟨7, hi⟩ => exact row_3_07 z hz0 hz1 ⟨7, hi⟩ j (Or.inl rfl)
  | ⟨8, hi⟩ => exact row_3_08 z hz0 hz1 ⟨8, hi⟩ j (Or.inl rfl)
  | ⟨9, hi⟩ => exact row_3_09 z hz0 hz1 ⟨9, hi⟩ j (Or.inl rfl)
  | ⟨10, hi⟩ => exact row_3_10 z hz0 hz1 ⟨10, hi⟩ j (Or.inl rfl)
  | ⟨11, hi⟩ => exact row_3_11 z hz0 hz1 ⟨11, hi⟩ j (Or.inl rfl)
  | ⟨12, hi⟩ => exact row_3_12 z hz0 hz1 ⟨12, hi⟩ j (Or.inl rfl)
  | ⟨13, hi⟩ => exact row_3_13 z hz0 hz1 ⟨13, hi⟩ j (Or.inl rfl)
  | ⟨14, hi⟩ => exact row_3_14 z hz0 hz1 ⟨14, hi⟩ j (Or.inl rfl)
  | ⟨15, hi⟩ => exact row_3_15 z hz0 hz1 ⟨15, hi⟩ j (Or.inl rfl)
  | ⟨16, hi⟩ => exact row_3_16 z hz0 hz1 ⟨16, hi⟩ j (Or.inl rfl)
  | ⟨17, hi⟩ => exact row_3_17 z hz0 hz1 ⟨17, hi⟩ j (Or.inl rfl)
  | ⟨18, hi⟩ => exact row_3_18 z hz0 hz1 ⟨18, hi⟩ j (Or.inl rfl)
  | ⟨19, hi⟩ => exact row_3_19 z hz0 hz1 ⟨19, hi⟩ j (Or.inl rfl)
  | ⟨20, hi⟩ => exact row_3_20 z hz0 hz1 ⟨20, hi⟩ j (Or.inl rfl)
  | ⟨21, hi⟩ => exact row_3_21 z hz0 hz1 ⟨21, hi⟩ j (Or.inl rfl)
  | ⟨22, hi⟩ => exact row_3_22 z hz0 hz1 ⟨22, hi⟩ j (Or.inl rfl)
  | ⟨23, hi⟩ => exact row_3_23 z hz0 hz1 ⟨23, hi⟩ j (Or.inl rfl)
  | ⟨24, hi⟩ => exact row_3_00 z hz0 hz1 ⟨24, hi⟩ j (Or.inr rfl)
  | ⟨25, hi⟩ => exact row_3_01 z hz0 hz1 ⟨25, hi⟩ j (Or.inr rfl)
  | ⟨26, hi⟩ => exact row_3_02 z hz0 hz1 ⟨26, hi⟩ j (Or.inr rfl)
  | ⟨27, hi⟩ => exact row_3_03 z hz0 hz1 ⟨27, hi⟩ j (Or.inr rfl)
  | ⟨28, hi⟩ => exact row_3_04 z hz0 hz1 ⟨28, hi⟩ j (Or.inr rfl)
  | ⟨29, hi⟩ => exact row_3_05 z hz0 hz1 ⟨29, hi⟩ j (Or.inr rfl)
  | ⟨30, hi⟩ => exact row_3_06 z hz0 hz1 ⟨30, hi⟩ j (Or.inr rfl)
  | ⟨31, hi⟩ => exact row_3_07 z hz0 hz1 ⟨31, hi⟩ j (Or.inr rfl)
  | ⟨32, hi⟩ => exact row_3_08 z hz0 hz1 ⟨32, hi⟩ j (Or.inr rfl)
  | ⟨33, hi⟩ => exact row_3_09 z hz0 hz1 ⟨33, hi⟩ j (Or.inr rfl)
  | ⟨34, hi⟩ => exact row_3_10 z hz0 hz1 ⟨34, hi⟩ j (Or.inr rfl)
  | ⟨35, hi⟩ => exact row_3_11 z hz0 hz1 ⟨35, hi⟩ j (Or.inr rfl)
  | ⟨36, hi⟩ => exact row_3_12 z hz0 hz1 ⟨36, hi⟩ j (Or.inr rfl)
  | ⟨37, hi⟩ => exact row_3_13 z hz0 hz1 ⟨37, hi⟩ j (Or.inr rfl)
  | ⟨38, hi⟩ => exact row_3_14 z hz0 hz1 ⟨38, hi⟩ j (Or.inr rfl)
  | ⟨39, hi⟩ => exact row_3_15 z hz0 hz1 ⟨39, hi⟩ j (Or.inr rfl)
  | ⟨40, hi⟩ => exact row_3_16 z hz0 hz1 ⟨40, hi⟩ j (Or.inr rfl)
  | ⟨41, hi⟩ => exact row_3_17 z hz0 hz1 ⟨41, hi⟩ j (Or.inr rfl)
  | ⟨42, hi⟩ => exact row_3_18 z hz0 hz1 ⟨42, hi⟩ j (Or.inr rfl)
  | ⟨43, hi⟩ => exact row_3_19 z hz0 hz1 ⟨43, hi⟩ j (Or.inr rfl)
  | ⟨44, hi⟩ => exact row_3_20 z hz0 hz1 ⟨44, hi⟩ j (Or.inr rfl)
  | ⟨45, hi⟩ => exact row_3_21 z hz0 hz1 ⟨45, hi⟩ j (Or.inr rfl)
  | ⟨46, hi⟩ => exact row_3_22 z hz0 hz1 ⟨46, hi⟩ j (Or.inr rfl)
  | ⟨47, hi⟩ => exact row_3_23 z hz0 hz1 ⟨47, hi⟩ j (Or.inr rfl)
  | ⟨k+48, hi⟩ => exact absurd hi (by omega)
theorem full_rows (m : ℤ) (hm : m=2 ∨ m=3) (z : ℝ)
    (hz0 : 0<z) (hz1 : z<1) (i j : Fin (24+24)) :
    Q m z i j = scale z * realify (E m (H z)) i j := by
  rcases hm with rfl | rfl
  · exact full_rows_2 z hz0 hz1 i j
  · exact full_rows_3 z hz0 hz1 i j

theorem E_nonneg_chart (m : ℤ) (hm : m=2 ∨ m=3) (z : ℝ)
    (hz0 : 0<z) (hz1 : z<1) (x : C24) :
    0 ≤ (CPhysLiteralSignedPotentialQuadratic223.pair x (E m (H z))).re := by
  let xr : Fin (24+24) → ℝ := Fin.addCases (fun i => (x i).re) (fun i => (x i).im)
  have hq := Q_nonneg m hm z hz0.le hz1.le xr
  have he : (∑ i : Fin (24+24), ∑ j : Fin (24+24), Q m z i j * xr i * xr j) =
      scale z * (∑ i : Fin (24+24), ∑ j : Fin (24+24),
        realify (E m (H z)) i j * xr i * xr j) := by
    simp only [full_rows m hm z hz0 hz1, Finset.mul_sum, mul_assoc]
  rw [he] at hq
  have hn := (mul_nonneg_iff_of_pos_left (scale_pos z hz0 hz1)).1 hq
  exact (CPhysRealification140.quadratic_realification (E m (H z)) x).symm ▸ hn

theorem E_nonneg (m : ℤ) (hm : m=2 ∨ m=3) (h : ℝ)
    (hh0 : 0<h) (hh1 : h<1) (x : C24) :
    0 ≤ (CPhysLiteralSignedPotentialQuadratic223.pair x (E m h)).re := by
  obtain ⟨hz0,hz1,he⟩ := inverse_chart h hh0 hh1
  have hn := E_nonneg_chart m hm (h/(1+s h)) hz0 hz1 x
  rwa [he] at hn
end CPhysLow074PhysicalResidual238

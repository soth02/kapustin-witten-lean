/-
Packet 097 lane C -- ALL 208 accepted-block restrictions of the parent's STRUCTURAL
table `KWJoin097.KtabAsm097`, directly consumable by `physicalK2_nonneg097_of_lanes`.

Every statement is an index statement about the actual accepted 094/095 tables;
no stored flags, no `sorry`, no new axiom, no weakening.
-/
import SparseRestrictions097
import PhysicalK2Final097
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace KWRestr097
open Finset KWMatrix062 KWCoords096 KWSparse097 KWPhysK2096 KWJoin097
theorem spm (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h * sq096 h = 1 - h ^ 2 := by
  rw [← pow_two]; exact Real.sq_sqrt hp.le
theorem sp2 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hp.le
theorem sp3 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 3 = (1 - h ^ 2) ^ 1 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp4 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 4 = (1 - h ^ 2) ^ 2 := by rw [← sp2 h hp]; ring
theorem sp5 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 5 = (1 - h ^ 2) ^ 2 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp6 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 6 = (1 - h ^ 2) ^ 3 := by rw [← sp2 h hp]; ring
theorem sp7 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 7 = (1 - h ^ 2) ^ 3 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp8 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 8 = (1 - h ^ 2) ^ 4 := by rw [← sp2 h hp]; ring
theorem sp9 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 9 = (1 - h ^ 2) ^ 4 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp10 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 10 = (1 - h ^ 2) ^ 5 := by rw [← sp2 h hp]; ring
theorem sp11 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 11 = (1 - h ^ 2) ^ 5 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp12 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 12 = (1 - h ^ 2) ^ 6 := by rw [← sp2 h hp]; ring
theorem sp13 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 13 = (1 - h ^ 2) ^ 6 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp14 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 14 = (1 - h ^ 2) ^ 7 := by rw [← sp2 h hp]; ring
theorem sp15 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 15 = (1 - h ^ 2) ^ 7 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp16 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 16 = (1 - h ^ 2) ^ 8 := by rw [← sp2 h hp]; ring
theorem sp17 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 17 = (1 - h ^ 2) ^ 8 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp18 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 18 = (1 - h ^ 2) ^ 9 := by rw [← sp2 h hp]; ring
theorem sp19 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 19 = (1 - h ^ 2) ^ 9 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp20 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 20 = (1 - h ^ 2) ^ 10 := by rw [← sp2 h hp]; ring
theorem sp21 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 21 = (1 - h ^ 2) ^ 10 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp22 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 22 = (1 - h ^ 2) ^ 11 := by rw [← sp2 h hp]; ring
theorem sp23 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 23 = (1 - h ^ 2) ^ 11 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp24 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 24 = (1 - h ^ 2) ^ 12 := by rw [← sp2 h hp]; ring
theorem sp25 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 25 = (1 - h ^ 2) ^ 12 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp26 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 26 = (1 - h ^ 2) ^ 13 := by rw [← sp2 h hp]; ring
theorem sp27 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 27 = (1 - h ^ 2) ^ 13 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp28 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 28 = (1 - h ^ 2) ^ 14 := by rw [← sp2 h hp]; ring
theorem sp29 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 29 = (1 - h ^ 2) ^ 14 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp30 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 30 = (1 - h ^ 2) ^ 15 := by rw [← sp2 h hp]; ring
theorem sp31 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 31 = (1 - h ^ 2) ^ 15 * sq096 h := by rw [← sp2 h hp]; ring
theorem sp32 (h : ℝ) (hp : (0 : ℝ) < 1 - h ^ 2) : sq096 h ^ 32 = (1 - h ^ 2) ^ 16 := by rw [← sp2 h hp]; ring

theorem colid_hard_0_0 : column062 (hardSlot096 0 0) = fun i => if i = (3 : Fin 48) then (1 : ℝ) else 0 := column062_2
theorem colid_hard_0_1 : column062 (hardSlot096 0 1) = fun i => if i = (9 : Fin 48) then (1 : ℝ) else 0 := column062_3
theorem colid_hard_0_2 : column062 (hardSlot096 0 2) = fun i => if i = (17 : Fin 48) then (1 : ℝ) else (if i = (19 : Fin 48) then (-1 : ℝ) else 0) := column062_12
theorem colid_hard_0_3 : column062 (hardSlot096 0 3) = fun i => if i = (30 : Fin 48) then (1 : ℝ) else 0 := column062_28
theorem colid_hard_0_4 : column062 (hardSlot096 0 4) = fun i => if i = (36 : Fin 48) then (1 : ℝ) else 0 := column062_29
theorem colid_hard_0_5 : column062 (hardSlot096 0 5) = fun i => if i = (40 : Fin 48) then (1 : ℝ) else (if i = (44 : Fin 48) then (1 : ℝ) else 0) := column062_38
theorem colid_hard_1_0 : column062 (hardSlot096 1 0) = fun i => if i = (6 : Fin 48) then (1 : ℝ) else 0 := column062_4
theorem colid_hard_1_1 : column062 (hardSlot096 1 1) = fun i => if i = (12 : Fin 48) then (1 : ℝ) else 0 := column062_5
theorem colid_hard_1_2 : column062 (hardSlot096 1 2) = fun i => if i = (16 : Fin 48) then (1 : ℝ) else (if i = (20 : Fin 48) then (1 : ℝ) else 0) := column062_14
theorem colid_hard_1_3 : column062 (hardSlot096 1 3) = fun i => if i = (27 : Fin 48) then (1 : ℝ) else 0 := column062_26
theorem colid_hard_1_4 : column062 (hardSlot096 1 4) = fun i => if i = (33 : Fin 48) then (1 : ℝ) else 0 := column062_27
theorem colid_hard_1_5 : column062 (hardSlot096 1 5) = fun i => if i = (41 : Fin 48) then (1 : ℝ) else (if i = (43 : Fin 48) then (-1 : ℝ) else 0) := column062_36
theorem colid_hard_2_0 : column062 (hardSlot096 2 0) = fun i => if i = (18 : Fin 48) then (1 : ℝ) else 0 := column062_6
theorem colid_hard_2_1 : column062 (hardSlot096 2 1) = fun i => if i = (4 : Fin 48) then (1 : ℝ) else (if i = (8 : Fin 48) then (1 : ℝ) else 0) := column062_16
theorem colid_hard_2_2 : column062 (hardSlot096 2 2) = fun i => if i = (10 : Fin 48) then (1 : ℝ) else (if i = (14 : Fin 48) then (-1 : ℝ) else 0) := column062_18
theorem colid_hard_2_3 : column062 (hardSlot096 2 3) = fun i => if i = (39 : Fin 48) then (1 : ℝ) else 0 := column062_31
theorem colid_hard_2_4 : column062 (hardSlot096 2 4) = fun i => if i = (29 : Fin 48) then (1 : ℝ) else (if i = (31 : Fin 48) then (-1 : ℝ) else 0) := column062_44
theorem colid_hard_2_5 : column062 (hardSlot096 2 5) = fun i => if i = (35 : Fin 48) then (1 : ℝ) else (if i = (37 : Fin 48) then (1 : ℝ) else 0) := column062_46
theorem colid_hard_3_0 : column062 (hardSlot096 3 0) = fun i => if i = (15 : Fin 48) then (1 : ℝ) else 0 := column062_7
theorem colid_hard_3_1 : column062 (hardSlot096 3 1) = fun i => if i = (5 : Fin 48) then (1 : ℝ) else (if i = (7 : Fin 48) then (-1 : ℝ) else 0) := column062_20
theorem colid_hard_3_2 : column062 (hardSlot096 3 2) = fun i => if i = (11 : Fin 48) then (1 : ℝ) else (if i = (13 : Fin 48) then (1 : ℝ) else 0) := column062_22
theorem colid_hard_3_3 : column062 (hardSlot096 3 3) = fun i => if i = (42 : Fin 48) then (1 : ℝ) else 0 := column062_30
theorem colid_hard_3_4 : column062 (hardSlot096 3 4) = fun i => if i = (28 : Fin 48) then (1 : ℝ) else (if i = (32 : Fin 48) then (1 : ℝ) else 0) := column062_40
theorem colid_hard_3_5 : column062 (hardSlot096 3 5) = fun i => if i = (34 : Fin 48) then (1 : ℝ) else (if i = (38 : Fin 48) then (-1 : ℝ) else 0) := column062_42
theorem colid_pair_0_0 : column062 (pairSlot096 0 0) = fun i => if i = (0 : Fin 48) then (1 : ℝ) else 0 := column062_0
theorem colid_pair_0_1 : column062 (pairSlot096 0 1) = fun i => if i = (45 : Fin 48) then (1 : ℝ) else 0 := column062_25
theorem colid_pair_1_0 : column062 (pairSlot096 1 0) = fun i => if i = (21 : Fin 48) then (1 : ℝ) else 0 := column062_1
theorem colid_pair_1_1 : column062 (pairSlot096 1 1) = fun i => if i = (24 : Fin 48) then (1 : ℝ) else 0 := column062_24
theorem colid_pair_2_0 : column062 (pairSlot096 2 0) = fun i => if i = (1 : Fin 48) then (1 : ℝ) else (if i = (23 : Fin 48) then (1 : ℝ) else 0) := column062_8
theorem colid_pair_2_1 : column062 (pairSlot096 2 1) = fun i => if i = (26 : Fin 48) then (1 : ℝ) else (if i = (46 : Fin 48) then (-1 : ℝ) else 0) := column062_35
theorem colid_pair_3_0 : column062 (pairSlot096 3 0) = fun i => if i = (1 : Fin 48) then (1 : ℝ) else (if i = (23 : Fin 48) then (-1 : ℝ) else 0) := column062_9
theorem colid_pair_3_1 : column062 (pairSlot096 3 1) = fun i => if i = (26 : Fin 48) then (1 : ℝ) else (if i = (46 : Fin 48) then (1 : ℝ) else 0) := column062_34
theorem colid_pair_4_0 : column062 (pairSlot096 4 0) = fun i => if i = (2 : Fin 48) then (1 : ℝ) else (if i = (22 : Fin 48) then (1 : ℝ) else 0) := column062_10
theorem colid_pair_4_1 : column062 (pairSlot096 4 1) = fun i => if i = (25 : Fin 48) then (1 : ℝ) else (if i = (47 : Fin 48) then (-1 : ℝ) else 0) := column062_33
theorem colid_pair_5_0 : column062 (pairSlot096 5 0) = fun i => if i = (2 : Fin 48) then (1 : ℝ) else (if i = (22 : Fin 48) then (-1 : ℝ) else 0) := column062_11
theorem colid_pair_5_1 : column062 (pairSlot096 5 1) = fun i => if i = (25 : Fin 48) then (1 : ℝ) else (if i = (47 : Fin 48) then (1 : ℝ) else 0) := column062_32
theorem colid_pair_6_0 : column062 (pairSlot096 6 0) = fun i => if i = (17 : Fin 48) then (1 : ℝ) else (if i = (19 : Fin 48) then (1 : ℝ) else 0) := column062_13
theorem colid_pair_6_1 : column062 (pairSlot096 6 1) = fun i => if i = (40 : Fin 48) then (1 : ℝ) else (if i = (44 : Fin 48) then (-1 : ℝ) else 0) := column062_39
theorem colid_pair_7_0 : column062 (pairSlot096 7 0) = fun i => if i = (16 : Fin 48) then (1 : ℝ) else (if i = (20 : Fin 48) then (-1 : ℝ) else 0) := column062_15
theorem colid_pair_7_1 : column062 (pairSlot096 7 1) = fun i => if i = (41 : Fin 48) then (1 : ℝ) else (if i = (43 : Fin 48) then (1 : ℝ) else 0) := column062_37
theorem colid_quart_0_0 : column062 (quartSlot096 0 0) = fun i => if i = (4 : Fin 48) then (1 : ℝ) else (if i = (8 : Fin 48) then (-1 : ℝ) else 0) := column062_17
theorem colid_quart_0_1 : column062 (quartSlot096 0 1) = fun i => if i = (10 : Fin 48) then (1 : ℝ) else (if i = (14 : Fin 48) then (1 : ℝ) else 0) := column062_19
theorem colid_quart_0_2 : column062 (quartSlot096 0 2) = fun i => if i = (29 : Fin 48) then (1 : ℝ) else (if i = (31 : Fin 48) then (1 : ℝ) else 0) := column062_45
theorem colid_quart_0_3 : column062 (quartSlot096 0 3) = fun i => if i = (35 : Fin 48) then (1 : ℝ) else (if i = (37 : Fin 48) then (-1 : ℝ) else 0) := column062_47
theorem colid_quart_1_0 : column062 (quartSlot096 1 0) = fun i => if i = (5 : Fin 48) then (1 : ℝ) else (if i = (7 : Fin 48) then (1 : ℝ) else 0) := column062_21
theorem colid_quart_1_1 : column062 (quartSlot096 1 1) = fun i => if i = (11 : Fin 48) then (1 : ℝ) else (if i = (13 : Fin 48) then (-1 : ℝ) else 0) := column062_23
theorem colid_quart_1_2 : column062 (quartSlot096 1 2) = fun i => if i = (28 : Fin 48) then (1 : ℝ) else (if i = (32 : Fin 48) then (-1 : ℝ) else 0) := column062_41
theorem colid_quart_1_3 : column062 (quartSlot096 1 3) = fun i => if i = (34 : Fin 48) then (1 : ℝ) else (if i = (38 : Fin 48) then (1 : ℝ) else 0) := column062_43

theorem rt_0_0 (h : ℝ) : Rtab097 h (0 : Fin 24) (0 : Fin 24) = -h ^ 2 / (2 : ℝ) - sq096 h ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + (2 : ℝ) * sq096 h ^ 2 / h ^ 2 := rfl
theorem rt_1_1 (h : ℝ) : Rtab097 h (1 : Fin 24) (1 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_1_23 (h : ℝ) : Rtab097 h (1 : Fin 24) (23 : Fin 24) = -(1 : ℝ) + sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := rfl
theorem rt_2_2 (h : ℝ) : Rtab097 h (2 : Fin 24) (2 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_2_22 (h : ℝ) : Rtab097 h (2 : Fin 24) (22 : Fin 24) = (1 : ℝ) - sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_3_3 (h : ℝ) : Rtab097 h (3 : Fin 24) (3 : Fin 24) = -h ^ 2 / (2 : ℝ) - sq096 h ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (2 : ℝ) * sq096 h ^ 2 / h ^ 2 := rfl
theorem rt_3_9 (h : ℝ) : Rtab097 h (3 : Fin 24) (9 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem rt_3_17 (h : ℝ) : Rtab097 h (3 : Fin 24) (17 : Fin 24) = -(2 : ℝ) * h := rfl
theorem rt_3_19 (h : ℝ) : Rtab097 h (3 : Fin 24) (19 : Fin 24) = (2 : ℝ) * h := rfl
theorem rt_4_4 (h : ℝ) : Rtab097 h (4 : Fin 24) (4 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_4_8 (h : ℝ) : Rtab097 h (4 : Fin 24) (8 : Fin 24) = -(4 : ℝ) * h ^ 2 + (1 : ℝ) + sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := rfl
theorem rt_4_10 (h : ℝ) : Rtab097 h (4 : Fin 24) (10 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem rt_4_14 (h : ℝ) : Rtab097 h (4 : Fin 24) (14 : Fin 24) = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := rfl
theorem rt_4_18 (h : ℝ) : Rtab097 h (4 : Fin 24) (18 : Fin 24) = -(2 : ℝ) * h := rfl
theorem rt_5_5 (h : ℝ) : Rtab097 h (5 : Fin 24) (5 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_5_7 (h : ℝ) : Rtab097 h (5 : Fin 24) (7 : Fin 24) = (4 : ℝ) * h ^ 2 - (1 : ℝ) - sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_5_11 (h : ℝ) : Rtab097 h (5 : Fin 24) (11 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem rt_5_13 (h : ℝ) : Rtab097 h (5 : Fin 24) (13 : Fin 24) = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := rfl
theorem rt_5_15 (h : ℝ) : Rtab097 h (5 : Fin 24) (15 : Fin 24) = (2 : ℝ) * h := rfl
theorem rt_6_6 (h : ℝ) : Rtab097 h (6 : Fin 24) (6 : Fin 24) = -h ^ 2 / (2 : ℝ) - sq096 h ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (2 : ℝ) * sq096 h ^ 2 / h ^ 2 := rfl
theorem rt_6_12 (h : ℝ) : Rtab097 h (6 : Fin 24) (12 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem rt_6_16 (h : ℝ) : Rtab097 h (6 : Fin 24) (16 : Fin 24) = (2 : ℝ) * h := rfl
theorem rt_6_20 (h : ℝ) : Rtab097 h (6 : Fin 24) (20 : Fin 24) = (2 : ℝ) * h := rfl
theorem rt_7_5 (h : ℝ) : Rtab097 h (7 : Fin 24) (5 : Fin 24) = (4 : ℝ) * h ^ 2 - (1 : ℝ) - sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_7_7 (h : ℝ) : Rtab097 h (7 : Fin 24) (7 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_7_11 (h : ℝ) : Rtab097 h (7 : Fin 24) (11 : Fin 24) = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := rfl
theorem rt_7_13 (h : ℝ) : Rtab097 h (7 : Fin 24) (13 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem rt_7_15 (h : ℝ) : Rtab097 h (7 : Fin 24) (15 : Fin 24) = -(2 : ℝ) * h := rfl
theorem rt_8_4 (h : ℝ) : Rtab097 h (8 : Fin 24) (4 : Fin 24) = -(4 : ℝ) * h ^ 2 + (1 : ℝ) + sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := rfl
theorem rt_8_8 (h : ℝ) : Rtab097 h (8 : Fin 24) (8 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_8_10 (h : ℝ) : Rtab097 h (8 : Fin 24) (10 : Fin 24) = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := rfl
theorem rt_8_14 (h : ℝ) : Rtab097 h (8 : Fin 24) (14 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem rt_8_18 (h : ℝ) : Rtab097 h (8 : Fin 24) (18 : Fin 24) = -(2 : ℝ) * h := rfl
theorem rt_9_3 (h : ℝ) : Rtab097 h (9 : Fin 24) (3 : Fin 24) = 0 := rfl
theorem rt_9_9 (h : ℝ) : Rtab097 h (9 : Fin 24) (9 : Fin 24) = -h ^ 2 / (2 : ℝ) - sq096 h ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + (2 : ℝ) * sq096 h ^ 2 / h ^ 2 := rfl
theorem rt_9_17 (h : ℝ) : Rtab097 h (9 : Fin 24) (17 : Fin 24) = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_9_19 (h : ℝ) : Rtab097 h (9 : Fin 24) (19 : Fin 24) = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_10_4 (h : ℝ) : Rtab097 h (10 : Fin 24) (4 : Fin 24) = 0 := rfl
theorem rt_10_8 (h : ℝ) : Rtab097 h (10 : Fin 24) (8 : Fin 24) = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := rfl
theorem rt_10_10 (h : ℝ) : Rtab097 h (10 : Fin 24) (10 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_10_14 (h : ℝ) : Rtab097 h (10 : Fin 24) (14 : Fin 24) = -(4 : ℝ) * h ^ 2 + (3 : ℝ) - sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := rfl
theorem rt_10_18 (h : ℝ) : Rtab097 h (10 : Fin 24) (18 : Fin 24) = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_11_5 (h : ℝ) : Rtab097 h (11 : Fin 24) (5 : Fin 24) = 0 := rfl
theorem rt_11_7 (h : ℝ) : Rtab097 h (11 : Fin 24) (7 : Fin 24) = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := rfl
theorem rt_11_11 (h : ℝ) : Rtab097 h (11 : Fin 24) (11 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_11_13 (h : ℝ) : Rtab097 h (11 : Fin 24) (13 : Fin 24) = (4 : ℝ) * h ^ 2 - (3 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_11_15 (h : ℝ) : Rtab097 h (11 : Fin 24) (15 : Fin 24) = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_12_6 (h : ℝ) : Rtab097 h (12 : Fin 24) (6 : Fin 24) = 0 := rfl
theorem rt_12_12 (h : ℝ) : Rtab097 h (12 : Fin 24) (12 : Fin 24) = -h ^ 2 / (2 : ℝ) - sq096 h ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + (2 : ℝ) * sq096 h ^ 2 / h ^ 2 := rfl
theorem rt_12_16 (h : ℝ) : Rtab097 h (12 : Fin 24) (16 : Fin 24) = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_12_20 (h : ℝ) : Rtab097 h (12 : Fin 24) (20 : Fin 24) = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_13_5 (h : ℝ) : Rtab097 h (13 : Fin 24) (5 : Fin 24) = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := rfl
theorem rt_13_7 (h : ℝ) : Rtab097 h (13 : Fin 24) (7 : Fin 24) = 0 := rfl
theorem rt_13_11 (h : ℝ) : Rtab097 h (13 : Fin 24) (11 : Fin 24) = (4 : ℝ) * h ^ 2 - (3 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_13_13 (h : ℝ) : Rtab097 h (13 : Fin 24) (13 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_13_15 (h : ℝ) : Rtab097 h (13 : Fin 24) (15 : Fin 24) = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_14_4 (h : ℝ) : Rtab097 h (14 : Fin 24) (4 : Fin 24) = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := rfl
theorem rt_14_8 (h : ℝ) : Rtab097 h (14 : Fin 24) (8 : Fin 24) = 0 := rfl
theorem rt_14_10 (h : ℝ) : Rtab097 h (14 : Fin 24) (10 : Fin 24) = -(4 : ℝ) * h ^ 2 + (3 : ℝ) - sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := rfl
theorem rt_14_14 (h : ℝ) : Rtab097 h (14 : Fin 24) (14 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_14_18 (h : ℝ) : Rtab097 h (14 : Fin 24) (18 : Fin 24) = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_15_5 (h : ℝ) : Rtab097 h (15 : Fin 24) (5 : Fin 24) = (2 : ℝ) * h := rfl
theorem rt_15_7 (h : ℝ) : Rtab097 h (15 : Fin 24) (7 : Fin 24) = -(2 : ℝ) * h := rfl
theorem rt_15_11 (h : ℝ) : Rtab097 h (15 : Fin 24) (11 : Fin 24) = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_15_13 (h : ℝ) : Rtab097 h (15 : Fin 24) (13 : Fin 24) = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_15_15 (h : ℝ) : Rtab097 h (15 : Fin 24) (15 : Fin 24) = -h ^ 2 / (2 : ℝ) - sq096 h ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (2 : ℝ) * sq096 h ^ 2 / h ^ 2 := rfl
theorem rt_16_6 (h : ℝ) : Rtab097 h (16 : Fin 24) (6 : Fin 24) = (2 : ℝ) * h := rfl
theorem rt_16_12 (h : ℝ) : Rtab097 h (16 : Fin 24) (12 : Fin 24) = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_16_16 (h : ℝ) : Rtab097 h (16 : Fin 24) (16 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_16_20 (h : ℝ) : Rtab097 h (16 : Fin 24) (20 : Fin 24) = -(1 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_17_3 (h : ℝ) : Rtab097 h (17 : Fin 24) (3 : Fin 24) = -(2 : ℝ) * h := rfl
theorem rt_17_9 (h : ℝ) : Rtab097 h (17 : Fin 24) (9 : Fin 24) = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_17_17 (h : ℝ) : Rtab097 h (17 : Fin 24) (17 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_17_19 (h : ℝ) : Rtab097 h (17 : Fin 24) (19 : Fin 24) = (1 : ℝ) - sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := rfl
theorem rt_18_4 (h : ℝ) : Rtab097 h (18 : Fin 24) (4 : Fin 24) = -(2 : ℝ) * h := rfl
theorem rt_18_8 (h : ℝ) : Rtab097 h (18 : Fin 24) (8 : Fin 24) = -(2 : ℝ) * h := rfl
theorem rt_18_10 (h : ℝ) : Rtab097 h (18 : Fin 24) (10 : Fin 24) = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_18_14 (h : ℝ) : Rtab097 h (18 : Fin 24) (14 : Fin 24) = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_18_18 (h : ℝ) : Rtab097 h (18 : Fin 24) (18 : Fin 24) = -h ^ 2 / (2 : ℝ) - sq096 h ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (2 : ℝ) * sq096 h ^ 2 / h ^ 2 := rfl
theorem rt_19_3 (h : ℝ) : Rtab097 h (19 : Fin 24) (3 : Fin 24) = (2 : ℝ) * h := rfl
theorem rt_19_9 (h : ℝ) : Rtab097 h (19 : Fin 24) (9 : Fin 24) = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_19_17 (h : ℝ) : Rtab097 h (19 : Fin 24) (17 : Fin 24) = (1 : ℝ) - sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := rfl
theorem rt_19_19 (h : ℝ) : Rtab097 h (19 : Fin 24) (19 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_20_6 (h : ℝ) : Rtab097 h (20 : Fin 24) (6 : Fin 24) = (2 : ℝ) * h := rfl
theorem rt_20_12 (h : ℝ) : Rtab097 h (20 : Fin 24) (12 : Fin 24) = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := rfl
theorem rt_20_16 (h : ℝ) : Rtab097 h (20 : Fin 24) (16 : Fin 24) = -(1 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_20_20 (h : ℝ) : Rtab097 h (20 : Fin 24) (20 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_21_21 (h : ℝ) : Rtab097 h (21 : Fin 24) (21 : Fin 24) = -h ^ 2 / (2 : ℝ) - sq096 h ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + (2 : ℝ) * sq096 h ^ 2 / h ^ 2 := rfl
theorem rt_22_2 (h : ℝ) : Rtab097 h (22 : Fin 24) (2 : Fin 24) = (1 : ℝ) - sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_22_22 (h : ℝ) : Rtab097 h (22 : Fin 24) (22 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem rt_23_1 (h : ℝ) : Rtab097 h (23 : Fin 24) (1 : Fin 24) = -(1 : ℝ) + sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := rfl
theorem rt_23_23 (h : ℝ) : Rtab097 h (23 : Fin 24) (23 : Fin 24) = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem st_0_21 (h : ℝ) : Stab097 h (0 : Fin 24) (21 : Fin 24) = -(2 : ℝ) / sq096 h ^ 2 := rfl
theorem st_1_2 (h : ℝ) : Stab097 h (1 : Fin 24) (2 : Fin 24) = -(2 : ℝ) := rfl
theorem st_1_22 (h : ℝ) : Stab097 h (1 : Fin 24) (22 : Fin 24) = -(2 : ℝ) / sq096 h ^ 2 := rfl
theorem st_2_1 (h : ℝ) : Stab097 h (2 : Fin 24) (1 : Fin 24) = (2 : ℝ) := rfl
theorem st_2_23 (h : ℝ) : Stab097 h (2 : Fin 24) (23 : Fin 24) = -(2 : ℝ) / sq096 h ^ 2 := rfl
theorem st_3_6 (h : ℝ) : Stab097 h (3 : Fin 24) (6 : Fin 24) = 0 := rfl
theorem st_3_12 (h : ℝ) : Stab097 h (3 : Fin 24) (12 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem st_3_16 (h : ℝ) : Stab097 h (3 : Fin 24) (16 : Fin 24) = 0 := rfl
theorem st_3_20 (h : ℝ) : Stab097 h (3 : Fin 24) (20 : Fin 24) = 0 := rfl
theorem st_4_5 (h : ℝ) : Stab097 h (4 : Fin 24) (5 : Fin 24) = -(2 : ℝ) := rfl
theorem st_4_7 (h : ℝ) : Stab097 h (4 : Fin 24) (7 : Fin 24) = 0 := rfl
theorem st_4_11 (h : ℝ) : Stab097 h (4 : Fin 24) (11 : Fin 24) = 0 := rfl
theorem st_4_13 (h : ℝ) : Stab097 h (4 : Fin 24) (13 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem st_4_15 (h : ℝ) : Stab097 h (4 : Fin 24) (15 : Fin 24) = 0 := rfl
theorem st_5_4 (h : ℝ) : Stab097 h (5 : Fin 24) (4 : Fin 24) = (2 : ℝ) := rfl
theorem st_5_8 (h : ℝ) : Stab097 h (5 : Fin 24) (8 : Fin 24) = 0 := rfl
theorem st_5_10 (h : ℝ) : Stab097 h (5 : Fin 24) (10 : Fin 24) = 0 := rfl
theorem st_5_14 (h : ℝ) : Stab097 h (5 : Fin 24) (14 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem st_5_18 (h : ℝ) : Stab097 h (5 : Fin 24) (18 : Fin 24) = 0 := rfl
theorem st_6_3 (h : ℝ) : Stab097 h (6 : Fin 24) (3 : Fin 24) = 0 := rfl
theorem st_6_9 (h : ℝ) : Stab097 h (6 : Fin 24) (9 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem st_6_17 (h : ℝ) : Stab097 h (6 : Fin 24) (17 : Fin 24) = 0 := rfl
theorem st_6_19 (h : ℝ) : Stab097 h (6 : Fin 24) (19 : Fin 24) = 0 := rfl
theorem st_7_4 (h : ℝ) : Stab097 h (7 : Fin 24) (4 : Fin 24) = 0 := rfl
theorem st_7_8 (h : ℝ) : Stab097 h (7 : Fin 24) (8 : Fin 24) = -(2 : ℝ) := rfl
theorem st_7_10 (h : ℝ) : Stab097 h (7 : Fin 24) (10 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem st_7_14 (h : ℝ) : Stab097 h (7 : Fin 24) (14 : Fin 24) = 0 := rfl
theorem st_7_18 (h : ℝ) : Stab097 h (7 : Fin 24) (18 : Fin 24) = 0 := rfl
theorem st_8_5 (h : ℝ) : Stab097 h (8 : Fin 24) (5 : Fin 24) = 0 := rfl
theorem st_8_7 (h : ℝ) : Stab097 h (8 : Fin 24) (7 : Fin 24) = (2 : ℝ) := rfl
theorem st_8_11 (h : ℝ) : Stab097 h (8 : Fin 24) (11 : Fin 24) = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := rfl
theorem st_8_13 (h : ℝ) : Stab097 h (8 : Fin 24) (13 : Fin 24) = 0 := rfl
theorem st_8_15 (h : ℝ) : Stab097 h (8 : Fin 24) (15 : Fin 24) = 0 := rfl
theorem st_9_6 (h : ℝ) : Stab097 h (9 : Fin 24) (6 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem st_9_12 (h : ℝ) : Stab097 h (9 : Fin 24) (12 : Fin 24) = (2 : ℝ) / sq096 h ^ 2 := rfl
theorem st_9_16 (h : ℝ) : Stab097 h (9 : Fin 24) (16 : Fin 24) = 0 := rfl
theorem st_9_20 (h : ℝ) : Stab097 h (9 : Fin 24) (20 : Fin 24) = 0 := rfl
theorem st_10_5 (h : ℝ) : Stab097 h (10 : Fin 24) (5 : Fin 24) = 0 := rfl
theorem st_10_7 (h : ℝ) : Stab097 h (10 : Fin 24) (7 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem st_10_11 (h : ℝ) : Stab097 h (10 : Fin 24) (11 : Fin 24) = -(2 : ℝ) := rfl
theorem st_10_13 (h : ℝ) : Stab097 h (10 : Fin 24) (13 : Fin 24) = (2 : ℝ) / sq096 h ^ 2 := rfl
theorem st_10_15 (h : ℝ) : Stab097 h (10 : Fin 24) (15 : Fin 24) = 0 := rfl
theorem st_11_4 (h : ℝ) : Stab097 h (11 : Fin 24) (4 : Fin 24) = 0 := rfl
theorem st_11_8 (h : ℝ) : Stab097 h (11 : Fin 24) (8 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem st_11_10 (h : ℝ) : Stab097 h (11 : Fin 24) (10 : Fin 24) = (2 : ℝ) := rfl
theorem st_11_14 (h : ℝ) : Stab097 h (11 : Fin 24) (14 : Fin 24) = (2 : ℝ) / sq096 h ^ 2 := rfl
theorem st_11_18 (h : ℝ) : Stab097 h (11 : Fin 24) (18 : Fin 24) = 0 := rfl
theorem st_12_3 (h : ℝ) : Stab097 h (12 : Fin 24) (3 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem st_12_9 (h : ℝ) : Stab097 h (12 : Fin 24) (9 : Fin 24) = -(2 : ℝ) / sq096 h ^ 2 := rfl
theorem st_12_17 (h : ℝ) : Stab097 h (12 : Fin 24) (17 : Fin 24) = 0 := rfl
theorem st_12_19 (h : ℝ) : Stab097 h (12 : Fin 24) (19 : Fin 24) = 0 := rfl
theorem st_13_4 (h : ℝ) : Stab097 h (13 : Fin 24) (4 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem st_13_8 (h : ℝ) : Stab097 h (13 : Fin 24) (8 : Fin 24) = 0 := rfl
theorem st_13_10 (h : ℝ) : Stab097 h (13 : Fin 24) (10 : Fin 24) = -(2 : ℝ) / sq096 h ^ 2 := rfl
theorem st_13_14 (h : ℝ) : Stab097 h (13 : Fin 24) (14 : Fin 24) = -(2 : ℝ) := rfl
theorem st_13_18 (h : ℝ) : Stab097 h (13 : Fin 24) (18 : Fin 24) = 0 := rfl
theorem st_14_5 (h : ℝ) : Stab097 h (14 : Fin 24) (5 : Fin 24) = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := rfl
theorem st_14_7 (h : ℝ) : Stab097 h (14 : Fin 24) (7 : Fin 24) = 0 := rfl
theorem st_14_11 (h : ℝ) : Stab097 h (14 : Fin 24) (11 : Fin 24) = -(2 : ℝ) / sq096 h ^ 2 := rfl
theorem st_14_13 (h : ℝ) : Stab097 h (14 : Fin 24) (13 : Fin 24) = (2 : ℝ) := rfl
theorem st_14_15 (h : ℝ) : Stab097 h (14 : Fin 24) (15 : Fin 24) = 0 := rfl
theorem st_15_4 (h : ℝ) : Stab097 h (15 : Fin 24) (4 : Fin 24) = 0 := rfl
theorem st_15_8 (h : ℝ) : Stab097 h (15 : Fin 24) (8 : Fin 24) = 0 := rfl
theorem st_15_10 (h : ℝ) : Stab097 h (15 : Fin 24) (10 : Fin 24) = 0 := rfl
theorem st_15_14 (h : ℝ) : Stab097 h (15 : Fin 24) (14 : Fin 24) = 0 := rfl
theorem st_15_18 (h : ℝ) : Stab097 h (15 : Fin 24) (18 : Fin 24) = 0 := rfl
theorem st_16_3 (h : ℝ) : Stab097 h (16 : Fin 24) (3 : Fin 24) = 0 := rfl
theorem st_16_9 (h : ℝ) : Stab097 h (16 : Fin 24) (9 : Fin 24) = 0 := rfl
theorem st_16_17 (h : ℝ) : Stab097 h (16 : Fin 24) (17 : Fin 24) = -(2 : ℝ) := rfl
theorem st_16_19 (h : ℝ) : Stab097 h (16 : Fin 24) (19 : Fin 24) = 0 := rfl
theorem st_17_6 (h : ℝ) : Stab097 h (17 : Fin 24) (6 : Fin 24) = 0 := rfl
theorem st_17_12 (h : ℝ) : Stab097 h (17 : Fin 24) (12 : Fin 24) = 0 := rfl
theorem st_17_16 (h : ℝ) : Stab097 h (17 : Fin 24) (16 : Fin 24) = (2 : ℝ) := rfl
theorem st_17_20 (h : ℝ) : Stab097 h (17 : Fin 24) (20 : Fin 24) = 0 := rfl
theorem st_18_5 (h : ℝ) : Stab097 h (18 : Fin 24) (5 : Fin 24) = 0 := rfl
theorem st_18_7 (h : ℝ) : Stab097 h (18 : Fin 24) (7 : Fin 24) = 0 := rfl
theorem st_18_11 (h : ℝ) : Stab097 h (18 : Fin 24) (11 : Fin 24) = 0 := rfl
theorem st_18_13 (h : ℝ) : Stab097 h (18 : Fin 24) (13 : Fin 24) = 0 := rfl
theorem st_18_15 (h : ℝ) : Stab097 h (18 : Fin 24) (15 : Fin 24) = 0 := rfl
theorem st_19_6 (h : ℝ) : Stab097 h (19 : Fin 24) (6 : Fin 24) = 0 := rfl
theorem st_19_12 (h : ℝ) : Stab097 h (19 : Fin 24) (12 : Fin 24) = 0 := rfl
theorem st_19_16 (h : ℝ) : Stab097 h (19 : Fin 24) (16 : Fin 24) = 0 := rfl
theorem st_19_20 (h : ℝ) : Stab097 h (19 : Fin 24) (20 : Fin 24) = -(2 : ℝ) := rfl
theorem st_20_3 (h : ℝ) : Stab097 h (20 : Fin 24) (3 : Fin 24) = 0 := rfl
theorem st_20_9 (h : ℝ) : Stab097 h (20 : Fin 24) (9 : Fin 24) = 0 := rfl
theorem st_20_17 (h : ℝ) : Stab097 h (20 : Fin 24) (17 : Fin 24) = 0 := rfl
theorem st_20_19 (h : ℝ) : Stab097 h (20 : Fin 24) (19 : Fin 24) = (2 : ℝ) := rfl
theorem st_21_0 (h : ℝ) : Stab097 h (21 : Fin 24) (0 : Fin 24) = (2 : ℝ) / sq096 h ^ 2 := rfl
theorem st_22_1 (h : ℝ) : Stab097 h (22 : Fin 24) (1 : Fin 24) = (2 : ℝ) / sq096 h ^ 2 := rfl
theorem st_22_23 (h : ℝ) : Stab097 h (22 : Fin 24) (23 : Fin 24) = -(2 : ℝ) := rfl
theorem st_23_2 (h : ℝ) : Stab097 h (23 : Fin 24) (2 : Fin 24) = (2 : ℝ) / sq096 h ^ 2 := rfl
theorem st_23_22 (h : ℝ) : Stab097 h (23 : Fin 24) (22 : Fin 24) = (2 : ℝ) := rfl

theorem ka_0_0 (h : ℝ) : KtabAsm097 h (0 : Fin 48) (0 : Fin 48) = Rtab097 h (0 : Fin 24) (0 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_0_45 (h : ℝ) : KtabAsm097 h (0 : Fin 48) (45 : Fin 48) = -2 * Stab097 h (0 : Fin 24) (21 : Fin 24) := rfl
theorem ka_1_1 (h : ℝ) : KtabAsm097 h (1 : Fin 48) (1 : Fin 48) = Rtab097 h (1 : Fin 24) (1 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_1_23 (h : ℝ) : KtabAsm097 h (1 : Fin 48) (23 : Fin 48) = Rtab097 h (1 : Fin 24) (23 : Fin 24) + 0 := rfl
theorem ka_1_26 (h : ℝ) : KtabAsm097 h (1 : Fin 48) (26 : Fin 48) = -2 * Stab097 h (1 : Fin 24) (2 : Fin 24) := rfl
theorem ka_1_46 (h : ℝ) : KtabAsm097 h (1 : Fin 48) (46 : Fin 48) = -2 * Stab097 h (1 : Fin 24) (22 : Fin 24) := rfl
theorem ka_2_2 (h : ℝ) : KtabAsm097 h (2 : Fin 48) (2 : Fin 48) = Rtab097 h (2 : Fin 24) (2 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_2_22 (h : ℝ) : KtabAsm097 h (2 : Fin 48) (22 : Fin 48) = Rtab097 h (2 : Fin 24) (22 : Fin 24) + 0 := rfl
theorem ka_2_25 (h : ℝ) : KtabAsm097 h (2 : Fin 48) (25 : Fin 48) = -2 * Stab097 h (2 : Fin 24) (1 : Fin 24) := rfl
theorem ka_2_47 (h : ℝ) : KtabAsm097 h (2 : Fin 48) (47 : Fin 48) = -2 * Stab097 h (2 : Fin 24) (23 : Fin 24) := rfl
theorem ka_3_3 (h : ℝ) : KtabAsm097 h (3 : Fin 48) (3 : Fin 48) = Rtab097 h (3 : Fin 24) (3 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_3_9 (h : ℝ) : KtabAsm097 h (3 : Fin 48) (9 : Fin 48) = Rtab097 h (3 : Fin 24) (9 : Fin 24) + 0 := rfl
theorem ka_3_17 (h : ℝ) : KtabAsm097 h (3 : Fin 48) (17 : Fin 48) = Rtab097 h (3 : Fin 24) (17 : Fin 24) + 0 := rfl
theorem ka_3_19 (h : ℝ) : KtabAsm097 h (3 : Fin 48) (19 : Fin 48) = Rtab097 h (3 : Fin 24) (19 : Fin 24) + 0 := rfl
theorem ka_3_30 (h : ℝ) : KtabAsm097 h (3 : Fin 48) (30 : Fin 48) = -2 * Stab097 h (3 : Fin 24) (6 : Fin 24) := rfl
theorem ka_3_36 (h : ℝ) : KtabAsm097 h (3 : Fin 48) (36 : Fin 48) = -2 * Stab097 h (3 : Fin 24) (12 : Fin 24) := rfl
theorem ka_3_40 (h : ℝ) : KtabAsm097 h (3 : Fin 48) (40 : Fin 48) = -2 * Stab097 h (3 : Fin 24) (16 : Fin 24) := rfl
theorem ka_3_44 (h : ℝ) : KtabAsm097 h (3 : Fin 48) (44 : Fin 48) = -2 * Stab097 h (3 : Fin 24) (20 : Fin 24) := rfl
theorem ka_4_4 (h : ℝ) : KtabAsm097 h (4 : Fin 48) (4 : Fin 48) = Rtab097 h (4 : Fin 24) (4 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_4_8 (h : ℝ) : KtabAsm097 h (4 : Fin 48) (8 : Fin 48) = Rtab097 h (4 : Fin 24) (8 : Fin 24) + 0 := rfl
theorem ka_4_10 (h : ℝ) : KtabAsm097 h (4 : Fin 48) (10 : Fin 48) = Rtab097 h (4 : Fin 24) (10 : Fin 24) + 0 := rfl
theorem ka_4_14 (h : ℝ) : KtabAsm097 h (4 : Fin 48) (14 : Fin 48) = Rtab097 h (4 : Fin 24) (14 : Fin 24) + 0 := rfl
theorem ka_4_18 (h : ℝ) : KtabAsm097 h (4 : Fin 48) (18 : Fin 48) = Rtab097 h (4 : Fin 24) (18 : Fin 24) + 0 := rfl
theorem ka_4_29 (h : ℝ) : KtabAsm097 h (4 : Fin 48) (29 : Fin 48) = -2 * Stab097 h (4 : Fin 24) (5 : Fin 24) := rfl
theorem ka_4_31 (h : ℝ) : KtabAsm097 h (4 : Fin 48) (31 : Fin 48) = -2 * Stab097 h (4 : Fin 24) (7 : Fin 24) := rfl
theorem ka_4_35 (h : ℝ) : KtabAsm097 h (4 : Fin 48) (35 : Fin 48) = -2 * Stab097 h (4 : Fin 24) (11 : Fin 24) := rfl
theorem ka_4_37 (h : ℝ) : KtabAsm097 h (4 : Fin 48) (37 : Fin 48) = -2 * Stab097 h (4 : Fin 24) (13 : Fin 24) := rfl
theorem ka_4_39 (h : ℝ) : KtabAsm097 h (4 : Fin 48) (39 : Fin 48) = -2 * Stab097 h (4 : Fin 24) (15 : Fin 24) := rfl
theorem ka_5_5 (h : ℝ) : KtabAsm097 h (5 : Fin 48) (5 : Fin 48) = Rtab097 h (5 : Fin 24) (5 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_5_7 (h : ℝ) : KtabAsm097 h (5 : Fin 48) (7 : Fin 48) = Rtab097 h (5 : Fin 24) (7 : Fin 24) + 0 := rfl
theorem ka_5_11 (h : ℝ) : KtabAsm097 h (5 : Fin 48) (11 : Fin 48) = Rtab097 h (5 : Fin 24) (11 : Fin 24) + 0 := rfl
theorem ka_5_13 (h : ℝ) : KtabAsm097 h (5 : Fin 48) (13 : Fin 48) = Rtab097 h (5 : Fin 24) (13 : Fin 24) + 0 := rfl
theorem ka_5_15 (h : ℝ) : KtabAsm097 h (5 : Fin 48) (15 : Fin 48) = Rtab097 h (5 : Fin 24) (15 : Fin 24) + 0 := rfl
theorem ka_5_28 (h : ℝ) : KtabAsm097 h (5 : Fin 48) (28 : Fin 48) = -2 * Stab097 h (5 : Fin 24) (4 : Fin 24) := rfl
theorem ka_5_32 (h : ℝ) : KtabAsm097 h (5 : Fin 48) (32 : Fin 48) = -2 * Stab097 h (5 : Fin 24) (8 : Fin 24) := rfl
theorem ka_5_34 (h : ℝ) : KtabAsm097 h (5 : Fin 48) (34 : Fin 48) = -2 * Stab097 h (5 : Fin 24) (10 : Fin 24) := rfl
theorem ka_5_38 (h : ℝ) : KtabAsm097 h (5 : Fin 48) (38 : Fin 48) = -2 * Stab097 h (5 : Fin 24) (14 : Fin 24) := rfl
theorem ka_5_42 (h : ℝ) : KtabAsm097 h (5 : Fin 48) (42 : Fin 48) = -2 * Stab097 h (5 : Fin 24) (18 : Fin 24) := rfl
theorem ka_6_6 (h : ℝ) : KtabAsm097 h (6 : Fin 48) (6 : Fin 48) = Rtab097 h (6 : Fin 24) (6 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_6_12 (h : ℝ) : KtabAsm097 h (6 : Fin 48) (12 : Fin 48) = Rtab097 h (6 : Fin 24) (12 : Fin 24) + 0 := rfl
theorem ka_6_16 (h : ℝ) : KtabAsm097 h (6 : Fin 48) (16 : Fin 48) = Rtab097 h (6 : Fin 24) (16 : Fin 24) + 0 := rfl
theorem ka_6_20 (h : ℝ) : KtabAsm097 h (6 : Fin 48) (20 : Fin 48) = Rtab097 h (6 : Fin 24) (20 : Fin 24) + 0 := rfl
theorem ka_6_27 (h : ℝ) : KtabAsm097 h (6 : Fin 48) (27 : Fin 48) = -2 * Stab097 h (6 : Fin 24) (3 : Fin 24) := rfl
theorem ka_6_33 (h : ℝ) : KtabAsm097 h (6 : Fin 48) (33 : Fin 48) = -2 * Stab097 h (6 : Fin 24) (9 : Fin 24) := rfl
theorem ka_6_41 (h : ℝ) : KtabAsm097 h (6 : Fin 48) (41 : Fin 48) = -2 * Stab097 h (6 : Fin 24) (17 : Fin 24) := rfl
theorem ka_6_43 (h : ℝ) : KtabAsm097 h (6 : Fin 48) (43 : Fin 48) = -2 * Stab097 h (6 : Fin 24) (19 : Fin 24) := rfl
theorem ka_7_5 (h : ℝ) : KtabAsm097 h (7 : Fin 48) (5 : Fin 48) = Rtab097 h (7 : Fin 24) (5 : Fin 24) + 0 := rfl
theorem ka_7_7 (h : ℝ) : KtabAsm097 h (7 : Fin 48) (7 : Fin 48) = Rtab097 h (7 : Fin 24) (7 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_7_11 (h : ℝ) : KtabAsm097 h (7 : Fin 48) (11 : Fin 48) = Rtab097 h (7 : Fin 24) (11 : Fin 24) + 0 := rfl
theorem ka_7_13 (h : ℝ) : KtabAsm097 h (7 : Fin 48) (13 : Fin 48) = Rtab097 h (7 : Fin 24) (13 : Fin 24) + 0 := rfl
theorem ka_7_15 (h : ℝ) : KtabAsm097 h (7 : Fin 48) (15 : Fin 48) = Rtab097 h (7 : Fin 24) (15 : Fin 24) + 0 := rfl
theorem ka_7_28 (h : ℝ) : KtabAsm097 h (7 : Fin 48) (28 : Fin 48) = -2 * Stab097 h (7 : Fin 24) (4 : Fin 24) := rfl
theorem ka_7_32 (h : ℝ) : KtabAsm097 h (7 : Fin 48) (32 : Fin 48) = -2 * Stab097 h (7 : Fin 24) (8 : Fin 24) := rfl
theorem ka_7_34 (h : ℝ) : KtabAsm097 h (7 : Fin 48) (34 : Fin 48) = -2 * Stab097 h (7 : Fin 24) (10 : Fin 24) := rfl
theorem ka_7_38 (h : ℝ) : KtabAsm097 h (7 : Fin 48) (38 : Fin 48) = -2 * Stab097 h (7 : Fin 24) (14 : Fin 24) := rfl
theorem ka_7_42 (h : ℝ) : KtabAsm097 h (7 : Fin 48) (42 : Fin 48) = -2 * Stab097 h (7 : Fin 24) (18 : Fin 24) := rfl
theorem ka_8_4 (h : ℝ) : KtabAsm097 h (8 : Fin 48) (4 : Fin 48) = Rtab097 h (8 : Fin 24) (4 : Fin 24) + 0 := rfl
theorem ka_8_8 (h : ℝ) : KtabAsm097 h (8 : Fin 48) (8 : Fin 48) = Rtab097 h (8 : Fin 24) (8 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_8_10 (h : ℝ) : KtabAsm097 h (8 : Fin 48) (10 : Fin 48) = Rtab097 h (8 : Fin 24) (10 : Fin 24) + 0 := rfl
theorem ka_8_14 (h : ℝ) : KtabAsm097 h (8 : Fin 48) (14 : Fin 48) = Rtab097 h (8 : Fin 24) (14 : Fin 24) + 0 := rfl
theorem ka_8_18 (h : ℝ) : KtabAsm097 h (8 : Fin 48) (18 : Fin 48) = Rtab097 h (8 : Fin 24) (18 : Fin 24) + 0 := rfl
theorem ka_8_29 (h : ℝ) : KtabAsm097 h (8 : Fin 48) (29 : Fin 48) = -2 * Stab097 h (8 : Fin 24) (5 : Fin 24) := rfl
theorem ka_8_31 (h : ℝ) : KtabAsm097 h (8 : Fin 48) (31 : Fin 48) = -2 * Stab097 h (8 : Fin 24) (7 : Fin 24) := rfl
theorem ka_8_35 (h : ℝ) : KtabAsm097 h (8 : Fin 48) (35 : Fin 48) = -2 * Stab097 h (8 : Fin 24) (11 : Fin 24) := rfl
theorem ka_8_37 (h : ℝ) : KtabAsm097 h (8 : Fin 48) (37 : Fin 48) = -2 * Stab097 h (8 : Fin 24) (13 : Fin 24) := rfl
theorem ka_8_39 (h : ℝ) : KtabAsm097 h (8 : Fin 48) (39 : Fin 48) = -2 * Stab097 h (8 : Fin 24) (15 : Fin 24) := rfl
theorem ka_9_3 (h : ℝ) : KtabAsm097 h (9 : Fin 48) (3 : Fin 48) = Rtab097 h (9 : Fin 24) (3 : Fin 24) + 0 := rfl
theorem ka_9_9 (h : ℝ) : KtabAsm097 h (9 : Fin 48) (9 : Fin 48) = Rtab097 h (9 : Fin 24) (9 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_9_17 (h : ℝ) : KtabAsm097 h (9 : Fin 48) (17 : Fin 48) = Rtab097 h (9 : Fin 24) (17 : Fin 24) + 0 := rfl
theorem ka_9_19 (h : ℝ) : KtabAsm097 h (9 : Fin 48) (19 : Fin 48) = Rtab097 h (9 : Fin 24) (19 : Fin 24) + 0 := rfl
theorem ka_9_30 (h : ℝ) : KtabAsm097 h (9 : Fin 48) (30 : Fin 48) = -2 * Stab097 h (9 : Fin 24) (6 : Fin 24) := rfl
theorem ka_9_36 (h : ℝ) : KtabAsm097 h (9 : Fin 48) (36 : Fin 48) = -2 * Stab097 h (9 : Fin 24) (12 : Fin 24) := rfl
theorem ka_9_40 (h : ℝ) : KtabAsm097 h (9 : Fin 48) (40 : Fin 48) = -2 * Stab097 h (9 : Fin 24) (16 : Fin 24) := rfl
theorem ka_9_44 (h : ℝ) : KtabAsm097 h (9 : Fin 48) (44 : Fin 48) = -2 * Stab097 h (9 : Fin 24) (20 : Fin 24) := rfl
theorem ka_10_4 (h : ℝ) : KtabAsm097 h (10 : Fin 48) (4 : Fin 48) = Rtab097 h (10 : Fin 24) (4 : Fin 24) + 0 := rfl
theorem ka_10_8 (h : ℝ) : KtabAsm097 h (10 : Fin 48) (8 : Fin 48) = Rtab097 h (10 : Fin 24) (8 : Fin 24) + 0 := rfl
theorem ka_10_10 (h : ℝ) : KtabAsm097 h (10 : Fin 48) (10 : Fin 48) = Rtab097 h (10 : Fin 24) (10 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_10_14 (h : ℝ) : KtabAsm097 h (10 : Fin 48) (14 : Fin 48) = Rtab097 h (10 : Fin 24) (14 : Fin 24) + 0 := rfl
theorem ka_10_18 (h : ℝ) : KtabAsm097 h (10 : Fin 48) (18 : Fin 48) = Rtab097 h (10 : Fin 24) (18 : Fin 24) + 0 := rfl
theorem ka_10_29 (h : ℝ) : KtabAsm097 h (10 : Fin 48) (29 : Fin 48) = -2 * Stab097 h (10 : Fin 24) (5 : Fin 24) := rfl
theorem ka_10_31 (h : ℝ) : KtabAsm097 h (10 : Fin 48) (31 : Fin 48) = -2 * Stab097 h (10 : Fin 24) (7 : Fin 24) := rfl
theorem ka_10_35 (h : ℝ) : KtabAsm097 h (10 : Fin 48) (35 : Fin 48) = -2 * Stab097 h (10 : Fin 24) (11 : Fin 24) := rfl
theorem ka_10_37 (h : ℝ) : KtabAsm097 h (10 : Fin 48) (37 : Fin 48) = -2 * Stab097 h (10 : Fin 24) (13 : Fin 24) := rfl
theorem ka_10_39 (h : ℝ) : KtabAsm097 h (10 : Fin 48) (39 : Fin 48) = -2 * Stab097 h (10 : Fin 24) (15 : Fin 24) := rfl
theorem ka_11_5 (h : ℝ) : KtabAsm097 h (11 : Fin 48) (5 : Fin 48) = Rtab097 h (11 : Fin 24) (5 : Fin 24) + 0 := rfl
theorem ka_11_7 (h : ℝ) : KtabAsm097 h (11 : Fin 48) (7 : Fin 48) = Rtab097 h (11 : Fin 24) (7 : Fin 24) + 0 := rfl
theorem ka_11_11 (h : ℝ) : KtabAsm097 h (11 : Fin 48) (11 : Fin 48) = Rtab097 h (11 : Fin 24) (11 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_11_13 (h : ℝ) : KtabAsm097 h (11 : Fin 48) (13 : Fin 48) = Rtab097 h (11 : Fin 24) (13 : Fin 24) + 0 := rfl
theorem ka_11_15 (h : ℝ) : KtabAsm097 h (11 : Fin 48) (15 : Fin 48) = Rtab097 h (11 : Fin 24) (15 : Fin 24) + 0 := rfl
theorem ka_11_28 (h : ℝ) : KtabAsm097 h (11 : Fin 48) (28 : Fin 48) = -2 * Stab097 h (11 : Fin 24) (4 : Fin 24) := rfl
theorem ka_11_32 (h : ℝ) : KtabAsm097 h (11 : Fin 48) (32 : Fin 48) = -2 * Stab097 h (11 : Fin 24) (8 : Fin 24) := rfl
theorem ka_11_34 (h : ℝ) : KtabAsm097 h (11 : Fin 48) (34 : Fin 48) = -2 * Stab097 h (11 : Fin 24) (10 : Fin 24) := rfl
theorem ka_11_38 (h : ℝ) : KtabAsm097 h (11 : Fin 48) (38 : Fin 48) = -2 * Stab097 h (11 : Fin 24) (14 : Fin 24) := rfl
theorem ka_11_42 (h : ℝ) : KtabAsm097 h (11 : Fin 48) (42 : Fin 48) = -2 * Stab097 h (11 : Fin 24) (18 : Fin 24) := rfl
theorem ka_12_6 (h : ℝ) : KtabAsm097 h (12 : Fin 48) (6 : Fin 48) = Rtab097 h (12 : Fin 24) (6 : Fin 24) + 0 := rfl
theorem ka_12_12 (h : ℝ) : KtabAsm097 h (12 : Fin 48) (12 : Fin 48) = Rtab097 h (12 : Fin 24) (12 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_12_16 (h : ℝ) : KtabAsm097 h (12 : Fin 48) (16 : Fin 48) = Rtab097 h (12 : Fin 24) (16 : Fin 24) + 0 := rfl
theorem ka_12_20 (h : ℝ) : KtabAsm097 h (12 : Fin 48) (20 : Fin 48) = Rtab097 h (12 : Fin 24) (20 : Fin 24) + 0 := rfl
theorem ka_12_27 (h : ℝ) : KtabAsm097 h (12 : Fin 48) (27 : Fin 48) = -2 * Stab097 h (12 : Fin 24) (3 : Fin 24) := rfl
theorem ka_12_33 (h : ℝ) : KtabAsm097 h (12 : Fin 48) (33 : Fin 48) = -2 * Stab097 h (12 : Fin 24) (9 : Fin 24) := rfl
theorem ka_12_41 (h : ℝ) : KtabAsm097 h (12 : Fin 48) (41 : Fin 48) = -2 * Stab097 h (12 : Fin 24) (17 : Fin 24) := rfl
theorem ka_12_43 (h : ℝ) : KtabAsm097 h (12 : Fin 48) (43 : Fin 48) = -2 * Stab097 h (12 : Fin 24) (19 : Fin 24) := rfl
theorem ka_13_5 (h : ℝ) : KtabAsm097 h (13 : Fin 48) (5 : Fin 48) = Rtab097 h (13 : Fin 24) (5 : Fin 24) + 0 := rfl
theorem ka_13_7 (h : ℝ) : KtabAsm097 h (13 : Fin 48) (7 : Fin 48) = Rtab097 h (13 : Fin 24) (7 : Fin 24) + 0 := rfl
theorem ka_13_11 (h : ℝ) : KtabAsm097 h (13 : Fin 48) (11 : Fin 48) = Rtab097 h (13 : Fin 24) (11 : Fin 24) + 0 := rfl
theorem ka_13_13 (h : ℝ) : KtabAsm097 h (13 : Fin 48) (13 : Fin 48) = Rtab097 h (13 : Fin 24) (13 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_13_15 (h : ℝ) : KtabAsm097 h (13 : Fin 48) (15 : Fin 48) = Rtab097 h (13 : Fin 24) (15 : Fin 24) + 0 := rfl
theorem ka_13_28 (h : ℝ) : KtabAsm097 h (13 : Fin 48) (28 : Fin 48) = -2 * Stab097 h (13 : Fin 24) (4 : Fin 24) := rfl
theorem ka_13_32 (h : ℝ) : KtabAsm097 h (13 : Fin 48) (32 : Fin 48) = -2 * Stab097 h (13 : Fin 24) (8 : Fin 24) := rfl
theorem ka_13_34 (h : ℝ) : KtabAsm097 h (13 : Fin 48) (34 : Fin 48) = -2 * Stab097 h (13 : Fin 24) (10 : Fin 24) := rfl
theorem ka_13_38 (h : ℝ) : KtabAsm097 h (13 : Fin 48) (38 : Fin 48) = -2 * Stab097 h (13 : Fin 24) (14 : Fin 24) := rfl
theorem ka_13_42 (h : ℝ) : KtabAsm097 h (13 : Fin 48) (42 : Fin 48) = -2 * Stab097 h (13 : Fin 24) (18 : Fin 24) := rfl
theorem ka_14_4 (h : ℝ) : KtabAsm097 h (14 : Fin 48) (4 : Fin 48) = Rtab097 h (14 : Fin 24) (4 : Fin 24) + 0 := rfl
theorem ka_14_8 (h : ℝ) : KtabAsm097 h (14 : Fin 48) (8 : Fin 48) = Rtab097 h (14 : Fin 24) (8 : Fin 24) + 0 := rfl
theorem ka_14_10 (h : ℝ) : KtabAsm097 h (14 : Fin 48) (10 : Fin 48) = Rtab097 h (14 : Fin 24) (10 : Fin 24) + 0 := rfl
theorem ka_14_14 (h : ℝ) : KtabAsm097 h (14 : Fin 48) (14 : Fin 48) = Rtab097 h (14 : Fin 24) (14 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_14_18 (h : ℝ) : KtabAsm097 h (14 : Fin 48) (18 : Fin 48) = Rtab097 h (14 : Fin 24) (18 : Fin 24) + 0 := rfl
theorem ka_14_29 (h : ℝ) : KtabAsm097 h (14 : Fin 48) (29 : Fin 48) = -2 * Stab097 h (14 : Fin 24) (5 : Fin 24) := rfl
theorem ka_14_31 (h : ℝ) : KtabAsm097 h (14 : Fin 48) (31 : Fin 48) = -2 * Stab097 h (14 : Fin 24) (7 : Fin 24) := rfl
theorem ka_14_35 (h : ℝ) : KtabAsm097 h (14 : Fin 48) (35 : Fin 48) = -2 * Stab097 h (14 : Fin 24) (11 : Fin 24) := rfl
theorem ka_14_37 (h : ℝ) : KtabAsm097 h (14 : Fin 48) (37 : Fin 48) = -2 * Stab097 h (14 : Fin 24) (13 : Fin 24) := rfl
theorem ka_14_39 (h : ℝ) : KtabAsm097 h (14 : Fin 48) (39 : Fin 48) = -2 * Stab097 h (14 : Fin 24) (15 : Fin 24) := rfl
theorem ka_15_5 (h : ℝ) : KtabAsm097 h (15 : Fin 48) (5 : Fin 48) = Rtab097 h (15 : Fin 24) (5 : Fin 24) + 0 := rfl
theorem ka_15_7 (h : ℝ) : KtabAsm097 h (15 : Fin 48) (7 : Fin 48) = Rtab097 h (15 : Fin 24) (7 : Fin 24) + 0 := rfl
theorem ka_15_11 (h : ℝ) : KtabAsm097 h (15 : Fin 48) (11 : Fin 48) = Rtab097 h (15 : Fin 24) (11 : Fin 24) + 0 := rfl
theorem ka_15_13 (h : ℝ) : KtabAsm097 h (15 : Fin 48) (13 : Fin 48) = Rtab097 h (15 : Fin 24) (13 : Fin 24) + 0 := rfl
theorem ka_15_15 (h : ℝ) : KtabAsm097 h (15 : Fin 48) (15 : Fin 48) = Rtab097 h (15 : Fin 24) (15 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_15_28 (h : ℝ) : KtabAsm097 h (15 : Fin 48) (28 : Fin 48) = -2 * Stab097 h (15 : Fin 24) (4 : Fin 24) := rfl
theorem ka_15_32 (h : ℝ) : KtabAsm097 h (15 : Fin 48) (32 : Fin 48) = -2 * Stab097 h (15 : Fin 24) (8 : Fin 24) := rfl
theorem ka_15_34 (h : ℝ) : KtabAsm097 h (15 : Fin 48) (34 : Fin 48) = -2 * Stab097 h (15 : Fin 24) (10 : Fin 24) := rfl
theorem ka_15_38 (h : ℝ) : KtabAsm097 h (15 : Fin 48) (38 : Fin 48) = -2 * Stab097 h (15 : Fin 24) (14 : Fin 24) := rfl
theorem ka_15_42 (h : ℝ) : KtabAsm097 h (15 : Fin 48) (42 : Fin 48) = -2 * Stab097 h (15 : Fin 24) (18 : Fin 24) := rfl
theorem ka_16_6 (h : ℝ) : KtabAsm097 h (16 : Fin 48) (6 : Fin 48) = Rtab097 h (16 : Fin 24) (6 : Fin 24) + 0 := rfl
theorem ka_16_12 (h : ℝ) : KtabAsm097 h (16 : Fin 48) (12 : Fin 48) = Rtab097 h (16 : Fin 24) (12 : Fin 24) + 0 := rfl
theorem ka_16_16 (h : ℝ) : KtabAsm097 h (16 : Fin 48) (16 : Fin 48) = Rtab097 h (16 : Fin 24) (16 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_16_20 (h : ℝ) : KtabAsm097 h (16 : Fin 48) (20 : Fin 48) = Rtab097 h (16 : Fin 24) (20 : Fin 24) + 0 := rfl
theorem ka_16_27 (h : ℝ) : KtabAsm097 h (16 : Fin 48) (27 : Fin 48) = -2 * Stab097 h (16 : Fin 24) (3 : Fin 24) := rfl
theorem ka_16_33 (h : ℝ) : KtabAsm097 h (16 : Fin 48) (33 : Fin 48) = -2 * Stab097 h (16 : Fin 24) (9 : Fin 24) := rfl
theorem ka_16_41 (h : ℝ) : KtabAsm097 h (16 : Fin 48) (41 : Fin 48) = -2 * Stab097 h (16 : Fin 24) (17 : Fin 24) := rfl
theorem ka_16_43 (h : ℝ) : KtabAsm097 h (16 : Fin 48) (43 : Fin 48) = -2 * Stab097 h (16 : Fin 24) (19 : Fin 24) := rfl
theorem ka_17_3 (h : ℝ) : KtabAsm097 h (17 : Fin 48) (3 : Fin 48) = Rtab097 h (17 : Fin 24) (3 : Fin 24) + 0 := rfl
theorem ka_17_9 (h : ℝ) : KtabAsm097 h (17 : Fin 48) (9 : Fin 48) = Rtab097 h (17 : Fin 24) (9 : Fin 24) + 0 := rfl
theorem ka_17_17 (h : ℝ) : KtabAsm097 h (17 : Fin 48) (17 : Fin 48) = Rtab097 h (17 : Fin 24) (17 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_17_19 (h : ℝ) : KtabAsm097 h (17 : Fin 48) (19 : Fin 48) = Rtab097 h (17 : Fin 24) (19 : Fin 24) + 0 := rfl
theorem ka_17_30 (h : ℝ) : KtabAsm097 h (17 : Fin 48) (30 : Fin 48) = -2 * Stab097 h (17 : Fin 24) (6 : Fin 24) := rfl
theorem ka_17_36 (h : ℝ) : KtabAsm097 h (17 : Fin 48) (36 : Fin 48) = -2 * Stab097 h (17 : Fin 24) (12 : Fin 24) := rfl
theorem ka_17_40 (h : ℝ) : KtabAsm097 h (17 : Fin 48) (40 : Fin 48) = -2 * Stab097 h (17 : Fin 24) (16 : Fin 24) := rfl
theorem ka_17_44 (h : ℝ) : KtabAsm097 h (17 : Fin 48) (44 : Fin 48) = -2 * Stab097 h (17 : Fin 24) (20 : Fin 24) := rfl
theorem ka_18_4 (h : ℝ) : KtabAsm097 h (18 : Fin 48) (4 : Fin 48) = Rtab097 h (18 : Fin 24) (4 : Fin 24) + 0 := rfl
theorem ka_18_8 (h : ℝ) : KtabAsm097 h (18 : Fin 48) (8 : Fin 48) = Rtab097 h (18 : Fin 24) (8 : Fin 24) + 0 := rfl
theorem ka_18_10 (h : ℝ) : KtabAsm097 h (18 : Fin 48) (10 : Fin 48) = Rtab097 h (18 : Fin 24) (10 : Fin 24) + 0 := rfl
theorem ka_18_14 (h : ℝ) : KtabAsm097 h (18 : Fin 48) (14 : Fin 48) = Rtab097 h (18 : Fin 24) (14 : Fin 24) + 0 := rfl
theorem ka_18_18 (h : ℝ) : KtabAsm097 h (18 : Fin 48) (18 : Fin 48) = Rtab097 h (18 : Fin 24) (18 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_18_29 (h : ℝ) : KtabAsm097 h (18 : Fin 48) (29 : Fin 48) = -2 * Stab097 h (18 : Fin 24) (5 : Fin 24) := rfl
theorem ka_18_31 (h : ℝ) : KtabAsm097 h (18 : Fin 48) (31 : Fin 48) = -2 * Stab097 h (18 : Fin 24) (7 : Fin 24) := rfl
theorem ka_18_35 (h : ℝ) : KtabAsm097 h (18 : Fin 48) (35 : Fin 48) = -2 * Stab097 h (18 : Fin 24) (11 : Fin 24) := rfl
theorem ka_18_37 (h : ℝ) : KtabAsm097 h (18 : Fin 48) (37 : Fin 48) = -2 * Stab097 h (18 : Fin 24) (13 : Fin 24) := rfl
theorem ka_18_39 (h : ℝ) : KtabAsm097 h (18 : Fin 48) (39 : Fin 48) = -2 * Stab097 h (18 : Fin 24) (15 : Fin 24) := rfl
theorem ka_19_3 (h : ℝ) : KtabAsm097 h (19 : Fin 48) (3 : Fin 48) = Rtab097 h (19 : Fin 24) (3 : Fin 24) + 0 := rfl
theorem ka_19_9 (h : ℝ) : KtabAsm097 h (19 : Fin 48) (9 : Fin 48) = Rtab097 h (19 : Fin 24) (9 : Fin 24) + 0 := rfl
theorem ka_19_17 (h : ℝ) : KtabAsm097 h (19 : Fin 48) (17 : Fin 48) = Rtab097 h (19 : Fin 24) (17 : Fin 24) + 0 := rfl
theorem ka_19_19 (h : ℝ) : KtabAsm097 h (19 : Fin 48) (19 : Fin 48) = Rtab097 h (19 : Fin 24) (19 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_19_30 (h : ℝ) : KtabAsm097 h (19 : Fin 48) (30 : Fin 48) = -2 * Stab097 h (19 : Fin 24) (6 : Fin 24) := rfl
theorem ka_19_36 (h : ℝ) : KtabAsm097 h (19 : Fin 48) (36 : Fin 48) = -2 * Stab097 h (19 : Fin 24) (12 : Fin 24) := rfl
theorem ka_19_40 (h : ℝ) : KtabAsm097 h (19 : Fin 48) (40 : Fin 48) = -2 * Stab097 h (19 : Fin 24) (16 : Fin 24) := rfl
theorem ka_19_44 (h : ℝ) : KtabAsm097 h (19 : Fin 48) (44 : Fin 48) = -2 * Stab097 h (19 : Fin 24) (20 : Fin 24) := rfl
theorem ka_20_6 (h : ℝ) : KtabAsm097 h (20 : Fin 48) (6 : Fin 48) = Rtab097 h (20 : Fin 24) (6 : Fin 24) + 0 := rfl
theorem ka_20_12 (h : ℝ) : KtabAsm097 h (20 : Fin 48) (12 : Fin 48) = Rtab097 h (20 : Fin 24) (12 : Fin 24) + 0 := rfl
theorem ka_20_16 (h : ℝ) : KtabAsm097 h (20 : Fin 48) (16 : Fin 48) = Rtab097 h (20 : Fin 24) (16 : Fin 24) + 0 := rfl
theorem ka_20_20 (h : ℝ) : KtabAsm097 h (20 : Fin 48) (20 : Fin 48) = Rtab097 h (20 : Fin 24) (20 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_20_27 (h : ℝ) : KtabAsm097 h (20 : Fin 48) (27 : Fin 48) = -2 * Stab097 h (20 : Fin 24) (3 : Fin 24) := rfl
theorem ka_20_33 (h : ℝ) : KtabAsm097 h (20 : Fin 48) (33 : Fin 48) = -2 * Stab097 h (20 : Fin 24) (9 : Fin 24) := rfl
theorem ka_20_41 (h : ℝ) : KtabAsm097 h (20 : Fin 48) (41 : Fin 48) = -2 * Stab097 h (20 : Fin 24) (17 : Fin 24) := rfl
theorem ka_20_43 (h : ℝ) : KtabAsm097 h (20 : Fin 48) (43 : Fin 48) = -2 * Stab097 h (20 : Fin 24) (19 : Fin 24) := rfl
theorem ka_21_21 (h : ℝ) : KtabAsm097 h (21 : Fin 48) (21 : Fin 48) = Rtab097 h (21 : Fin 24) (21 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_21_24 (h : ℝ) : KtabAsm097 h (21 : Fin 48) (24 : Fin 48) = -2 * Stab097 h (21 : Fin 24) (0 : Fin 24) := rfl
theorem ka_22_2 (h : ℝ) : KtabAsm097 h (22 : Fin 48) (2 : Fin 48) = Rtab097 h (22 : Fin 24) (2 : Fin 24) + 0 := rfl
theorem ka_22_22 (h : ℝ) : KtabAsm097 h (22 : Fin 48) (22 : Fin 48) = Rtab097 h (22 : Fin 24) (22 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_22_25 (h : ℝ) : KtabAsm097 h (22 : Fin 48) (25 : Fin 48) = -2 * Stab097 h (22 : Fin 24) (1 : Fin 24) := rfl
theorem ka_22_47 (h : ℝ) : KtabAsm097 h (22 : Fin 48) (47 : Fin 48) = -2 * Stab097 h (22 : Fin 24) (23 : Fin 24) := rfl
theorem ka_23_1 (h : ℝ) : KtabAsm097 h (23 : Fin 48) (1 : Fin 48) = Rtab097 h (23 : Fin 24) (1 : Fin 24) + 0 := rfl
theorem ka_23_23 (h : ℝ) : KtabAsm097 h (23 : Fin 48) (23 : Fin 48) = Rtab097 h (23 : Fin 24) (23 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_23_26 (h : ℝ) : KtabAsm097 h (23 : Fin 48) (26 : Fin 48) = -2 * Stab097 h (23 : Fin 24) (2 : Fin 24) := rfl
theorem ka_23_46 (h : ℝ) : KtabAsm097 h (23 : Fin 48) (46 : Fin 48) = -2 * Stab097 h (23 : Fin 24) (22 : Fin 24) := rfl
theorem ka_24_21 (h : ℝ) : KtabAsm097 h (24 : Fin 48) (21 : Fin 48) = 2 * Stab097 h (0 : Fin 24) (21 : Fin 24) := rfl
theorem ka_24_24 (h : ℝ) : KtabAsm097 h (24 : Fin 48) (24 : Fin 48) = Rtab097 h (0 : Fin 24) (0 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_25_2 (h : ℝ) : KtabAsm097 h (25 : Fin 48) (2 : Fin 48) = 2 * Stab097 h (1 : Fin 24) (2 : Fin 24) := rfl
theorem ka_25_22 (h : ℝ) : KtabAsm097 h (25 : Fin 48) (22 : Fin 48) = 2 * Stab097 h (1 : Fin 24) (22 : Fin 24) := rfl
theorem ka_25_25 (h : ℝ) : KtabAsm097 h (25 : Fin 48) (25 : Fin 48) = Rtab097 h (1 : Fin 24) (1 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_25_47 (h : ℝ) : KtabAsm097 h (25 : Fin 48) (47 : Fin 48) = Rtab097 h (1 : Fin 24) (23 : Fin 24) + 0 := rfl
theorem ka_26_1 (h : ℝ) : KtabAsm097 h (26 : Fin 48) (1 : Fin 48) = 2 * Stab097 h (2 : Fin 24) (1 : Fin 24) := rfl
theorem ka_26_23 (h : ℝ) : KtabAsm097 h (26 : Fin 48) (23 : Fin 48) = 2 * Stab097 h (2 : Fin 24) (23 : Fin 24) := rfl
theorem ka_26_26 (h : ℝ) : KtabAsm097 h (26 : Fin 48) (26 : Fin 48) = Rtab097 h (2 : Fin 24) (2 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_26_46 (h : ℝ) : KtabAsm097 h (26 : Fin 48) (46 : Fin 48) = Rtab097 h (2 : Fin 24) (22 : Fin 24) + 0 := rfl
theorem ka_27_6 (h : ℝ) : KtabAsm097 h (27 : Fin 48) (6 : Fin 48) = 2 * Stab097 h (3 : Fin 24) (6 : Fin 24) := rfl
theorem ka_27_12 (h : ℝ) : KtabAsm097 h (27 : Fin 48) (12 : Fin 48) = 2 * Stab097 h (3 : Fin 24) (12 : Fin 24) := rfl
theorem ka_27_16 (h : ℝ) : KtabAsm097 h (27 : Fin 48) (16 : Fin 48) = 2 * Stab097 h (3 : Fin 24) (16 : Fin 24) := rfl
theorem ka_27_20 (h : ℝ) : KtabAsm097 h (27 : Fin 48) (20 : Fin 48) = 2 * Stab097 h (3 : Fin 24) (20 : Fin 24) := rfl
theorem ka_27_27 (h : ℝ) : KtabAsm097 h (27 : Fin 48) (27 : Fin 48) = Rtab097 h (3 : Fin 24) (3 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_27_33 (h : ℝ) : KtabAsm097 h (27 : Fin 48) (33 : Fin 48) = Rtab097 h (3 : Fin 24) (9 : Fin 24) + 0 := rfl
theorem ka_27_41 (h : ℝ) : KtabAsm097 h (27 : Fin 48) (41 : Fin 48) = Rtab097 h (3 : Fin 24) (17 : Fin 24) + 0 := rfl
theorem ka_27_43 (h : ℝ) : KtabAsm097 h (27 : Fin 48) (43 : Fin 48) = Rtab097 h (3 : Fin 24) (19 : Fin 24) + 0 := rfl
theorem ka_28_5 (h : ℝ) : KtabAsm097 h (28 : Fin 48) (5 : Fin 48) = 2 * Stab097 h (4 : Fin 24) (5 : Fin 24) := rfl
theorem ka_28_7 (h : ℝ) : KtabAsm097 h (28 : Fin 48) (7 : Fin 48) = 2 * Stab097 h (4 : Fin 24) (7 : Fin 24) := rfl
theorem ka_28_11 (h : ℝ) : KtabAsm097 h (28 : Fin 48) (11 : Fin 48) = 2 * Stab097 h (4 : Fin 24) (11 : Fin 24) := rfl
theorem ka_28_13 (h : ℝ) : KtabAsm097 h (28 : Fin 48) (13 : Fin 48) = 2 * Stab097 h (4 : Fin 24) (13 : Fin 24) := rfl
theorem ka_28_15 (h : ℝ) : KtabAsm097 h (28 : Fin 48) (15 : Fin 48) = 2 * Stab097 h (4 : Fin 24) (15 : Fin 24) := rfl
theorem ka_28_28 (h : ℝ) : KtabAsm097 h (28 : Fin 48) (28 : Fin 48) = Rtab097 h (4 : Fin 24) (4 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_28_32 (h : ℝ) : KtabAsm097 h (28 : Fin 48) (32 : Fin 48) = Rtab097 h (4 : Fin 24) (8 : Fin 24) + 0 := rfl
theorem ka_28_34 (h : ℝ) : KtabAsm097 h (28 : Fin 48) (34 : Fin 48) = Rtab097 h (4 : Fin 24) (10 : Fin 24) + 0 := rfl
theorem ka_28_38 (h : ℝ) : KtabAsm097 h (28 : Fin 48) (38 : Fin 48) = Rtab097 h (4 : Fin 24) (14 : Fin 24) + 0 := rfl
theorem ka_28_42 (h : ℝ) : KtabAsm097 h (28 : Fin 48) (42 : Fin 48) = Rtab097 h (4 : Fin 24) (18 : Fin 24) + 0 := rfl
theorem ka_29_4 (h : ℝ) : KtabAsm097 h (29 : Fin 48) (4 : Fin 48) = 2 * Stab097 h (5 : Fin 24) (4 : Fin 24) := rfl
theorem ka_29_8 (h : ℝ) : KtabAsm097 h (29 : Fin 48) (8 : Fin 48) = 2 * Stab097 h (5 : Fin 24) (8 : Fin 24) := rfl
theorem ka_29_10 (h : ℝ) : KtabAsm097 h (29 : Fin 48) (10 : Fin 48) = 2 * Stab097 h (5 : Fin 24) (10 : Fin 24) := rfl
theorem ka_29_14 (h : ℝ) : KtabAsm097 h (29 : Fin 48) (14 : Fin 48) = 2 * Stab097 h (5 : Fin 24) (14 : Fin 24) := rfl
theorem ka_29_18 (h : ℝ) : KtabAsm097 h (29 : Fin 48) (18 : Fin 48) = 2 * Stab097 h (5 : Fin 24) (18 : Fin 24) := rfl
theorem ka_29_29 (h : ℝ) : KtabAsm097 h (29 : Fin 48) (29 : Fin 48) = Rtab097 h (5 : Fin 24) (5 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_29_31 (h : ℝ) : KtabAsm097 h (29 : Fin 48) (31 : Fin 48) = Rtab097 h (5 : Fin 24) (7 : Fin 24) + 0 := rfl
theorem ka_29_35 (h : ℝ) : KtabAsm097 h (29 : Fin 48) (35 : Fin 48) = Rtab097 h (5 : Fin 24) (11 : Fin 24) + 0 := rfl
theorem ka_29_37 (h : ℝ) : KtabAsm097 h (29 : Fin 48) (37 : Fin 48) = Rtab097 h (5 : Fin 24) (13 : Fin 24) + 0 := rfl
theorem ka_29_39 (h : ℝ) : KtabAsm097 h (29 : Fin 48) (39 : Fin 48) = Rtab097 h (5 : Fin 24) (15 : Fin 24) + 0 := rfl
theorem ka_30_3 (h : ℝ) : KtabAsm097 h (30 : Fin 48) (3 : Fin 48) = 2 * Stab097 h (6 : Fin 24) (3 : Fin 24) := rfl
theorem ka_30_9 (h : ℝ) : KtabAsm097 h (30 : Fin 48) (9 : Fin 48) = 2 * Stab097 h (6 : Fin 24) (9 : Fin 24) := rfl
theorem ka_30_17 (h : ℝ) : KtabAsm097 h (30 : Fin 48) (17 : Fin 48) = 2 * Stab097 h (6 : Fin 24) (17 : Fin 24) := rfl
theorem ka_30_19 (h : ℝ) : KtabAsm097 h (30 : Fin 48) (19 : Fin 48) = 2 * Stab097 h (6 : Fin 24) (19 : Fin 24) := rfl
theorem ka_30_30 (h : ℝ) : KtabAsm097 h (30 : Fin 48) (30 : Fin 48) = Rtab097 h (6 : Fin 24) (6 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_30_36 (h : ℝ) : KtabAsm097 h (30 : Fin 48) (36 : Fin 48) = Rtab097 h (6 : Fin 24) (12 : Fin 24) + 0 := rfl
theorem ka_30_40 (h : ℝ) : KtabAsm097 h (30 : Fin 48) (40 : Fin 48) = Rtab097 h (6 : Fin 24) (16 : Fin 24) + 0 := rfl
theorem ka_30_44 (h : ℝ) : KtabAsm097 h (30 : Fin 48) (44 : Fin 48) = Rtab097 h (6 : Fin 24) (20 : Fin 24) + 0 := rfl
theorem ka_31_4 (h : ℝ) : KtabAsm097 h (31 : Fin 48) (4 : Fin 48) = 2 * Stab097 h (7 : Fin 24) (4 : Fin 24) := rfl
theorem ka_31_8 (h : ℝ) : KtabAsm097 h (31 : Fin 48) (8 : Fin 48) = 2 * Stab097 h (7 : Fin 24) (8 : Fin 24) := rfl
theorem ka_31_10 (h : ℝ) : KtabAsm097 h (31 : Fin 48) (10 : Fin 48) = 2 * Stab097 h (7 : Fin 24) (10 : Fin 24) := rfl
theorem ka_31_14 (h : ℝ) : KtabAsm097 h (31 : Fin 48) (14 : Fin 48) = 2 * Stab097 h (7 : Fin 24) (14 : Fin 24) := rfl
theorem ka_31_18 (h : ℝ) : KtabAsm097 h (31 : Fin 48) (18 : Fin 48) = 2 * Stab097 h (7 : Fin 24) (18 : Fin 24) := rfl
theorem ka_31_29 (h : ℝ) : KtabAsm097 h (31 : Fin 48) (29 : Fin 48) = Rtab097 h (7 : Fin 24) (5 : Fin 24) + 0 := rfl
theorem ka_31_31 (h : ℝ) : KtabAsm097 h (31 : Fin 48) (31 : Fin 48) = Rtab097 h (7 : Fin 24) (7 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_31_35 (h : ℝ) : KtabAsm097 h (31 : Fin 48) (35 : Fin 48) = Rtab097 h (7 : Fin 24) (11 : Fin 24) + 0 := rfl
theorem ka_31_37 (h : ℝ) : KtabAsm097 h (31 : Fin 48) (37 : Fin 48) = Rtab097 h (7 : Fin 24) (13 : Fin 24) + 0 := rfl
theorem ka_31_39 (h : ℝ) : KtabAsm097 h (31 : Fin 48) (39 : Fin 48) = Rtab097 h (7 : Fin 24) (15 : Fin 24) + 0 := rfl
theorem ka_32_5 (h : ℝ) : KtabAsm097 h (32 : Fin 48) (5 : Fin 48) = 2 * Stab097 h (8 : Fin 24) (5 : Fin 24) := rfl
theorem ka_32_7 (h : ℝ) : KtabAsm097 h (32 : Fin 48) (7 : Fin 48) = 2 * Stab097 h (8 : Fin 24) (7 : Fin 24) := rfl
theorem ka_32_11 (h : ℝ) : KtabAsm097 h (32 : Fin 48) (11 : Fin 48) = 2 * Stab097 h (8 : Fin 24) (11 : Fin 24) := rfl
theorem ka_32_13 (h : ℝ) : KtabAsm097 h (32 : Fin 48) (13 : Fin 48) = 2 * Stab097 h (8 : Fin 24) (13 : Fin 24) := rfl
theorem ka_32_15 (h : ℝ) : KtabAsm097 h (32 : Fin 48) (15 : Fin 48) = 2 * Stab097 h (8 : Fin 24) (15 : Fin 24) := rfl
theorem ka_32_28 (h : ℝ) : KtabAsm097 h (32 : Fin 48) (28 : Fin 48) = Rtab097 h (8 : Fin 24) (4 : Fin 24) + 0 := rfl
theorem ka_32_32 (h : ℝ) : KtabAsm097 h (32 : Fin 48) (32 : Fin 48) = Rtab097 h (8 : Fin 24) (8 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_32_34 (h : ℝ) : KtabAsm097 h (32 : Fin 48) (34 : Fin 48) = Rtab097 h (8 : Fin 24) (10 : Fin 24) + 0 := rfl
theorem ka_32_38 (h : ℝ) : KtabAsm097 h (32 : Fin 48) (38 : Fin 48) = Rtab097 h (8 : Fin 24) (14 : Fin 24) + 0 := rfl
theorem ka_32_42 (h : ℝ) : KtabAsm097 h (32 : Fin 48) (42 : Fin 48) = Rtab097 h (8 : Fin 24) (18 : Fin 24) + 0 := rfl
theorem ka_33_6 (h : ℝ) : KtabAsm097 h (33 : Fin 48) (6 : Fin 48) = 2 * Stab097 h (9 : Fin 24) (6 : Fin 24) := rfl
theorem ka_33_12 (h : ℝ) : KtabAsm097 h (33 : Fin 48) (12 : Fin 48) = 2 * Stab097 h (9 : Fin 24) (12 : Fin 24) := rfl
theorem ka_33_16 (h : ℝ) : KtabAsm097 h (33 : Fin 48) (16 : Fin 48) = 2 * Stab097 h (9 : Fin 24) (16 : Fin 24) := rfl
theorem ka_33_20 (h : ℝ) : KtabAsm097 h (33 : Fin 48) (20 : Fin 48) = 2 * Stab097 h (9 : Fin 24) (20 : Fin 24) := rfl
theorem ka_33_27 (h : ℝ) : KtabAsm097 h (33 : Fin 48) (27 : Fin 48) = Rtab097 h (9 : Fin 24) (3 : Fin 24) + 0 := rfl
theorem ka_33_33 (h : ℝ) : KtabAsm097 h (33 : Fin 48) (33 : Fin 48) = Rtab097 h (9 : Fin 24) (9 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_33_41 (h : ℝ) : KtabAsm097 h (33 : Fin 48) (41 : Fin 48) = Rtab097 h (9 : Fin 24) (17 : Fin 24) + 0 := rfl
theorem ka_33_43 (h : ℝ) : KtabAsm097 h (33 : Fin 48) (43 : Fin 48) = Rtab097 h (9 : Fin 24) (19 : Fin 24) + 0 := rfl
theorem ka_34_5 (h : ℝ) : KtabAsm097 h (34 : Fin 48) (5 : Fin 48) = 2 * Stab097 h (10 : Fin 24) (5 : Fin 24) := rfl
theorem ka_34_7 (h : ℝ) : KtabAsm097 h (34 : Fin 48) (7 : Fin 48) = 2 * Stab097 h (10 : Fin 24) (7 : Fin 24) := rfl
theorem ka_34_11 (h : ℝ) : KtabAsm097 h (34 : Fin 48) (11 : Fin 48) = 2 * Stab097 h (10 : Fin 24) (11 : Fin 24) := rfl
theorem ka_34_13 (h : ℝ) : KtabAsm097 h (34 : Fin 48) (13 : Fin 48) = 2 * Stab097 h (10 : Fin 24) (13 : Fin 24) := rfl
theorem ka_34_15 (h : ℝ) : KtabAsm097 h (34 : Fin 48) (15 : Fin 48) = 2 * Stab097 h (10 : Fin 24) (15 : Fin 24) := rfl
theorem ka_34_28 (h : ℝ) : KtabAsm097 h (34 : Fin 48) (28 : Fin 48) = Rtab097 h (10 : Fin 24) (4 : Fin 24) + 0 := rfl
theorem ka_34_32 (h : ℝ) : KtabAsm097 h (34 : Fin 48) (32 : Fin 48) = Rtab097 h (10 : Fin 24) (8 : Fin 24) + 0 := rfl
theorem ka_34_34 (h : ℝ) : KtabAsm097 h (34 : Fin 48) (34 : Fin 48) = Rtab097 h (10 : Fin 24) (10 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_34_38 (h : ℝ) : KtabAsm097 h (34 : Fin 48) (38 : Fin 48) = Rtab097 h (10 : Fin 24) (14 : Fin 24) + 0 := rfl
theorem ka_34_42 (h : ℝ) : KtabAsm097 h (34 : Fin 48) (42 : Fin 48) = Rtab097 h (10 : Fin 24) (18 : Fin 24) + 0 := rfl
theorem ka_35_4 (h : ℝ) : KtabAsm097 h (35 : Fin 48) (4 : Fin 48) = 2 * Stab097 h (11 : Fin 24) (4 : Fin 24) := rfl
theorem ka_35_8 (h : ℝ) : KtabAsm097 h (35 : Fin 48) (8 : Fin 48) = 2 * Stab097 h (11 : Fin 24) (8 : Fin 24) := rfl
theorem ka_35_10 (h : ℝ) : KtabAsm097 h (35 : Fin 48) (10 : Fin 48) = 2 * Stab097 h (11 : Fin 24) (10 : Fin 24) := rfl
theorem ka_35_14 (h : ℝ) : KtabAsm097 h (35 : Fin 48) (14 : Fin 48) = 2 * Stab097 h (11 : Fin 24) (14 : Fin 24) := rfl
theorem ka_35_18 (h : ℝ) : KtabAsm097 h (35 : Fin 48) (18 : Fin 48) = 2 * Stab097 h (11 : Fin 24) (18 : Fin 24) := rfl
theorem ka_35_29 (h : ℝ) : KtabAsm097 h (35 : Fin 48) (29 : Fin 48) = Rtab097 h (11 : Fin 24) (5 : Fin 24) + 0 := rfl
theorem ka_35_31 (h : ℝ) : KtabAsm097 h (35 : Fin 48) (31 : Fin 48) = Rtab097 h (11 : Fin 24) (7 : Fin 24) + 0 := rfl
theorem ka_35_35 (h : ℝ) : KtabAsm097 h (35 : Fin 48) (35 : Fin 48) = Rtab097 h (11 : Fin 24) (11 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_35_37 (h : ℝ) : KtabAsm097 h (35 : Fin 48) (37 : Fin 48) = Rtab097 h (11 : Fin 24) (13 : Fin 24) + 0 := rfl
theorem ka_35_39 (h : ℝ) : KtabAsm097 h (35 : Fin 48) (39 : Fin 48) = Rtab097 h (11 : Fin 24) (15 : Fin 24) + 0 := rfl
theorem ka_36_3 (h : ℝ) : KtabAsm097 h (36 : Fin 48) (3 : Fin 48) = 2 * Stab097 h (12 : Fin 24) (3 : Fin 24) := rfl
theorem ka_36_9 (h : ℝ) : KtabAsm097 h (36 : Fin 48) (9 : Fin 48) = 2 * Stab097 h (12 : Fin 24) (9 : Fin 24) := rfl
theorem ka_36_17 (h : ℝ) : KtabAsm097 h (36 : Fin 48) (17 : Fin 48) = 2 * Stab097 h (12 : Fin 24) (17 : Fin 24) := rfl
theorem ka_36_19 (h : ℝ) : KtabAsm097 h (36 : Fin 48) (19 : Fin 48) = 2 * Stab097 h (12 : Fin 24) (19 : Fin 24) := rfl
theorem ka_36_30 (h : ℝ) : KtabAsm097 h (36 : Fin 48) (30 : Fin 48) = Rtab097 h (12 : Fin 24) (6 : Fin 24) + 0 := rfl
theorem ka_36_36 (h : ℝ) : KtabAsm097 h (36 : Fin 48) (36 : Fin 48) = Rtab097 h (12 : Fin 24) (12 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_36_40 (h : ℝ) : KtabAsm097 h (36 : Fin 48) (40 : Fin 48) = Rtab097 h (12 : Fin 24) (16 : Fin 24) + 0 := rfl
theorem ka_36_44 (h : ℝ) : KtabAsm097 h (36 : Fin 48) (44 : Fin 48) = Rtab097 h (12 : Fin 24) (20 : Fin 24) + 0 := rfl
theorem ka_37_4 (h : ℝ) : KtabAsm097 h (37 : Fin 48) (4 : Fin 48) = 2 * Stab097 h (13 : Fin 24) (4 : Fin 24) := rfl
theorem ka_37_8 (h : ℝ) : KtabAsm097 h (37 : Fin 48) (8 : Fin 48) = 2 * Stab097 h (13 : Fin 24) (8 : Fin 24) := rfl
theorem ka_37_10 (h : ℝ) : KtabAsm097 h (37 : Fin 48) (10 : Fin 48) = 2 * Stab097 h (13 : Fin 24) (10 : Fin 24) := rfl
theorem ka_37_14 (h : ℝ) : KtabAsm097 h (37 : Fin 48) (14 : Fin 48) = 2 * Stab097 h (13 : Fin 24) (14 : Fin 24) := rfl
theorem ka_37_18 (h : ℝ) : KtabAsm097 h (37 : Fin 48) (18 : Fin 48) = 2 * Stab097 h (13 : Fin 24) (18 : Fin 24) := rfl
theorem ka_37_29 (h : ℝ) : KtabAsm097 h (37 : Fin 48) (29 : Fin 48) = Rtab097 h (13 : Fin 24) (5 : Fin 24) + 0 := rfl
theorem ka_37_31 (h : ℝ) : KtabAsm097 h (37 : Fin 48) (31 : Fin 48) = Rtab097 h (13 : Fin 24) (7 : Fin 24) + 0 := rfl
theorem ka_37_35 (h : ℝ) : KtabAsm097 h (37 : Fin 48) (35 : Fin 48) = Rtab097 h (13 : Fin 24) (11 : Fin 24) + 0 := rfl
theorem ka_37_37 (h : ℝ) : KtabAsm097 h (37 : Fin 48) (37 : Fin 48) = Rtab097 h (13 : Fin 24) (13 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_37_39 (h : ℝ) : KtabAsm097 h (37 : Fin 48) (39 : Fin 48) = Rtab097 h (13 : Fin 24) (15 : Fin 24) + 0 := rfl
theorem ka_38_5 (h : ℝ) : KtabAsm097 h (38 : Fin 48) (5 : Fin 48) = 2 * Stab097 h (14 : Fin 24) (5 : Fin 24) := rfl
theorem ka_38_7 (h : ℝ) : KtabAsm097 h (38 : Fin 48) (7 : Fin 48) = 2 * Stab097 h (14 : Fin 24) (7 : Fin 24) := rfl
theorem ka_38_11 (h : ℝ) : KtabAsm097 h (38 : Fin 48) (11 : Fin 48) = 2 * Stab097 h (14 : Fin 24) (11 : Fin 24) := rfl
theorem ka_38_13 (h : ℝ) : KtabAsm097 h (38 : Fin 48) (13 : Fin 48) = 2 * Stab097 h (14 : Fin 24) (13 : Fin 24) := rfl
theorem ka_38_15 (h : ℝ) : KtabAsm097 h (38 : Fin 48) (15 : Fin 48) = 2 * Stab097 h (14 : Fin 24) (15 : Fin 24) := rfl
theorem ka_38_28 (h : ℝ) : KtabAsm097 h (38 : Fin 48) (28 : Fin 48) = Rtab097 h (14 : Fin 24) (4 : Fin 24) + 0 := rfl
theorem ka_38_32 (h : ℝ) : KtabAsm097 h (38 : Fin 48) (32 : Fin 48) = Rtab097 h (14 : Fin 24) (8 : Fin 24) + 0 := rfl
theorem ka_38_34 (h : ℝ) : KtabAsm097 h (38 : Fin 48) (34 : Fin 48) = Rtab097 h (14 : Fin 24) (10 : Fin 24) + 0 := rfl
theorem ka_38_38 (h : ℝ) : KtabAsm097 h (38 : Fin 48) (38 : Fin 48) = Rtab097 h (14 : Fin 24) (14 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_38_42 (h : ℝ) : KtabAsm097 h (38 : Fin 48) (42 : Fin 48) = Rtab097 h (14 : Fin 24) (18 : Fin 24) + 0 := rfl
theorem ka_39_4 (h : ℝ) : KtabAsm097 h (39 : Fin 48) (4 : Fin 48) = 2 * Stab097 h (15 : Fin 24) (4 : Fin 24) := rfl
theorem ka_39_8 (h : ℝ) : KtabAsm097 h (39 : Fin 48) (8 : Fin 48) = 2 * Stab097 h (15 : Fin 24) (8 : Fin 24) := rfl
theorem ka_39_10 (h : ℝ) : KtabAsm097 h (39 : Fin 48) (10 : Fin 48) = 2 * Stab097 h (15 : Fin 24) (10 : Fin 24) := rfl
theorem ka_39_14 (h : ℝ) : KtabAsm097 h (39 : Fin 48) (14 : Fin 48) = 2 * Stab097 h (15 : Fin 24) (14 : Fin 24) := rfl
theorem ka_39_18 (h : ℝ) : KtabAsm097 h (39 : Fin 48) (18 : Fin 48) = 2 * Stab097 h (15 : Fin 24) (18 : Fin 24) := rfl
theorem ka_39_29 (h : ℝ) : KtabAsm097 h (39 : Fin 48) (29 : Fin 48) = Rtab097 h (15 : Fin 24) (5 : Fin 24) + 0 := rfl
theorem ka_39_31 (h : ℝ) : KtabAsm097 h (39 : Fin 48) (31 : Fin 48) = Rtab097 h (15 : Fin 24) (7 : Fin 24) + 0 := rfl
theorem ka_39_35 (h : ℝ) : KtabAsm097 h (39 : Fin 48) (35 : Fin 48) = Rtab097 h (15 : Fin 24) (11 : Fin 24) + 0 := rfl
theorem ka_39_37 (h : ℝ) : KtabAsm097 h (39 : Fin 48) (37 : Fin 48) = Rtab097 h (15 : Fin 24) (13 : Fin 24) + 0 := rfl
theorem ka_39_39 (h : ℝ) : KtabAsm097 h (39 : Fin 48) (39 : Fin 48) = Rtab097 h (15 : Fin 24) (15 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_40_3 (h : ℝ) : KtabAsm097 h (40 : Fin 48) (3 : Fin 48) = 2 * Stab097 h (16 : Fin 24) (3 : Fin 24) := rfl
theorem ka_40_9 (h : ℝ) : KtabAsm097 h (40 : Fin 48) (9 : Fin 48) = 2 * Stab097 h (16 : Fin 24) (9 : Fin 24) := rfl
theorem ka_40_17 (h : ℝ) : KtabAsm097 h (40 : Fin 48) (17 : Fin 48) = 2 * Stab097 h (16 : Fin 24) (17 : Fin 24) := rfl
theorem ka_40_19 (h : ℝ) : KtabAsm097 h (40 : Fin 48) (19 : Fin 48) = 2 * Stab097 h (16 : Fin 24) (19 : Fin 24) := rfl
theorem ka_40_30 (h : ℝ) : KtabAsm097 h (40 : Fin 48) (30 : Fin 48) = Rtab097 h (16 : Fin 24) (6 : Fin 24) + 0 := rfl
theorem ka_40_36 (h : ℝ) : KtabAsm097 h (40 : Fin 48) (36 : Fin 48) = Rtab097 h (16 : Fin 24) (12 : Fin 24) + 0 := rfl
theorem ka_40_40 (h : ℝ) : KtabAsm097 h (40 : Fin 48) (40 : Fin 48) = Rtab097 h (16 : Fin 24) (16 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_40_44 (h : ℝ) : KtabAsm097 h (40 : Fin 48) (44 : Fin 48) = Rtab097 h (16 : Fin 24) (20 : Fin 24) + 0 := rfl
theorem ka_41_6 (h : ℝ) : KtabAsm097 h (41 : Fin 48) (6 : Fin 48) = 2 * Stab097 h (17 : Fin 24) (6 : Fin 24) := rfl
theorem ka_41_12 (h : ℝ) : KtabAsm097 h (41 : Fin 48) (12 : Fin 48) = 2 * Stab097 h (17 : Fin 24) (12 : Fin 24) := rfl
theorem ka_41_16 (h : ℝ) : KtabAsm097 h (41 : Fin 48) (16 : Fin 48) = 2 * Stab097 h (17 : Fin 24) (16 : Fin 24) := rfl
theorem ka_41_20 (h : ℝ) : KtabAsm097 h (41 : Fin 48) (20 : Fin 48) = 2 * Stab097 h (17 : Fin 24) (20 : Fin 24) := rfl
theorem ka_41_27 (h : ℝ) : KtabAsm097 h (41 : Fin 48) (27 : Fin 48) = Rtab097 h (17 : Fin 24) (3 : Fin 24) + 0 := rfl
theorem ka_41_33 (h : ℝ) : KtabAsm097 h (41 : Fin 48) (33 : Fin 48) = Rtab097 h (17 : Fin 24) (9 : Fin 24) + 0 := rfl
theorem ka_41_41 (h : ℝ) : KtabAsm097 h (41 : Fin 48) (41 : Fin 48) = Rtab097 h (17 : Fin 24) (17 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_41_43 (h : ℝ) : KtabAsm097 h (41 : Fin 48) (43 : Fin 48) = Rtab097 h (17 : Fin 24) (19 : Fin 24) + 0 := rfl
theorem ka_42_5 (h : ℝ) : KtabAsm097 h (42 : Fin 48) (5 : Fin 48) = 2 * Stab097 h (18 : Fin 24) (5 : Fin 24) := rfl
theorem ka_42_7 (h : ℝ) : KtabAsm097 h (42 : Fin 48) (7 : Fin 48) = 2 * Stab097 h (18 : Fin 24) (7 : Fin 24) := rfl
theorem ka_42_11 (h : ℝ) : KtabAsm097 h (42 : Fin 48) (11 : Fin 48) = 2 * Stab097 h (18 : Fin 24) (11 : Fin 24) := rfl
theorem ka_42_13 (h : ℝ) : KtabAsm097 h (42 : Fin 48) (13 : Fin 48) = 2 * Stab097 h (18 : Fin 24) (13 : Fin 24) := rfl
theorem ka_42_15 (h : ℝ) : KtabAsm097 h (42 : Fin 48) (15 : Fin 48) = 2 * Stab097 h (18 : Fin 24) (15 : Fin 24) := rfl
theorem ka_42_28 (h : ℝ) : KtabAsm097 h (42 : Fin 48) (28 : Fin 48) = Rtab097 h (18 : Fin 24) (4 : Fin 24) + 0 := rfl
theorem ka_42_32 (h : ℝ) : KtabAsm097 h (42 : Fin 48) (32 : Fin 48) = Rtab097 h (18 : Fin 24) (8 : Fin 24) + 0 := rfl
theorem ka_42_34 (h : ℝ) : KtabAsm097 h (42 : Fin 48) (34 : Fin 48) = Rtab097 h (18 : Fin 24) (10 : Fin 24) + 0 := rfl
theorem ka_42_38 (h : ℝ) : KtabAsm097 h (42 : Fin 48) (38 : Fin 48) = Rtab097 h (18 : Fin 24) (14 : Fin 24) + 0 := rfl
theorem ka_42_42 (h : ℝ) : KtabAsm097 h (42 : Fin 48) (42 : Fin 48) = Rtab097 h (18 : Fin 24) (18 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_43_6 (h : ℝ) : KtabAsm097 h (43 : Fin 48) (6 : Fin 48) = 2 * Stab097 h (19 : Fin 24) (6 : Fin 24) := rfl
theorem ka_43_12 (h : ℝ) : KtabAsm097 h (43 : Fin 48) (12 : Fin 48) = 2 * Stab097 h (19 : Fin 24) (12 : Fin 24) := rfl
theorem ka_43_16 (h : ℝ) : KtabAsm097 h (43 : Fin 48) (16 : Fin 48) = 2 * Stab097 h (19 : Fin 24) (16 : Fin 24) := rfl
theorem ka_43_20 (h : ℝ) : KtabAsm097 h (43 : Fin 48) (20 : Fin 48) = 2 * Stab097 h (19 : Fin 24) (20 : Fin 24) := rfl
theorem ka_43_27 (h : ℝ) : KtabAsm097 h (43 : Fin 48) (27 : Fin 48) = Rtab097 h (19 : Fin 24) (3 : Fin 24) + 0 := rfl
theorem ka_43_33 (h : ℝ) : KtabAsm097 h (43 : Fin 48) (33 : Fin 48) = Rtab097 h (19 : Fin 24) (9 : Fin 24) + 0 := rfl
theorem ka_43_41 (h : ℝ) : KtabAsm097 h (43 : Fin 48) (41 : Fin 48) = Rtab097 h (19 : Fin 24) (17 : Fin 24) + 0 := rfl
theorem ka_43_43 (h : ℝ) : KtabAsm097 h (43 : Fin 48) (43 : Fin 48) = Rtab097 h (19 : Fin 24) (19 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_44_3 (h : ℝ) : KtabAsm097 h (44 : Fin 48) (3 : Fin 48) = 2 * Stab097 h (20 : Fin 24) (3 : Fin 24) := rfl
theorem ka_44_9 (h : ℝ) : KtabAsm097 h (44 : Fin 48) (9 : Fin 48) = 2 * Stab097 h (20 : Fin 24) (9 : Fin 24) := rfl
theorem ka_44_17 (h : ℝ) : KtabAsm097 h (44 : Fin 48) (17 : Fin 48) = 2 * Stab097 h (20 : Fin 24) (17 : Fin 24) := rfl
theorem ka_44_19 (h : ℝ) : KtabAsm097 h (44 : Fin 48) (19 : Fin 48) = 2 * Stab097 h (20 : Fin 24) (19 : Fin 24) := rfl
theorem ka_44_30 (h : ℝ) : KtabAsm097 h (44 : Fin 48) (30 : Fin 48) = Rtab097 h (20 : Fin 24) (6 : Fin 24) + 0 := rfl
theorem ka_44_36 (h : ℝ) : KtabAsm097 h (44 : Fin 48) (36 : Fin 48) = Rtab097 h (20 : Fin 24) (12 : Fin 24) + 0 := rfl
theorem ka_44_40 (h : ℝ) : KtabAsm097 h (44 : Fin 48) (40 : Fin 48) = Rtab097 h (20 : Fin 24) (16 : Fin 24) + 0 := rfl
theorem ka_44_44 (h : ℝ) : KtabAsm097 h (44 : Fin 48) (44 : Fin 48) = Rtab097 h (20 : Fin 24) (20 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_45_0 (h : ℝ) : KtabAsm097 h (45 : Fin 48) (0 : Fin 48) = 2 * Stab097 h (21 : Fin 24) (0 : Fin 24) := rfl
theorem ka_45_45 (h : ℝ) : KtabAsm097 h (45 : Fin 48) (45 : Fin 48) = Rtab097 h (21 : Fin 24) (21 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_46_1 (h : ℝ) : KtabAsm097 h (46 : Fin 48) (1 : Fin 48) = 2 * Stab097 h (22 : Fin 24) (1 : Fin 24) := rfl
theorem ka_46_23 (h : ℝ) : KtabAsm097 h (46 : Fin 48) (23 : Fin 48) = 2 * Stab097 h (22 : Fin 24) (23 : Fin 24) := rfl
theorem ka_46_26 (h : ℝ) : KtabAsm097 h (46 : Fin 48) (26 : Fin 48) = Rtab097 h (22 : Fin 24) (2 : Fin 24) + 0 := rfl
theorem ka_46_46 (h : ℝ) : KtabAsm097 h (46 : Fin 48) (46 : Fin 48) = Rtab097 h (22 : Fin 24) (22 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl
theorem ka_47_2 (h : ℝ) : KtabAsm097 h (47 : Fin 48) (2 : Fin 48) = 2 * Stab097 h (23 : Fin 24) (2 : Fin 24) := rfl
theorem ka_47_22 (h : ℝ) : KtabAsm097 h (47 : Fin 48) (22 : Fin 48) = 2 * Stab097 h (23 : Fin 24) (22 : Fin 24) := rfl
theorem ka_47_25 (h : ℝ) : KtabAsm097 h (47 : Fin 48) (25 : Fin 48) = Rtab097 h (23 : Fin 24) (1 : Fin 24) + 0 := rfl
theorem ka_47_47 (h : ℝ) : KtabAsm097 h (47 : Fin 48) (47 : Fin 48) = Rtab097 h (23 : Fin 24) (23 : Fin 24) + (4 / (1 - h ^ 2) + 2) := rfl

theorem restr_hard_0_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 0) (hardSlot096 0 0) = KWHardK2094.K2block094 0 h 0 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 0 0 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (3 : Fin 48) (3 : Fin 48) colid_hard_0_0 colid_hard_0_0, ka_3_3, rt_3_3, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 0) (hardSlot096 0 1) = KWHardK2094.K2block094 0 h 0 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 0 1 = (0:ℝ) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (3 : Fin 48) (9 : Fin 48) colid_hard_0_0 colid_hard_0_1, ka_3_9, rt_3_9, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_0_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 0) (hardSlot096 0 2) = KWHardK2094.K2block094 0 h 0 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 0 2 = ((-4:ℝ)*h) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (3 : Fin 48) (17 : Fin 48) (19 : Fin 48) (-1 : ℝ) (by decide) colid_hard_0_0 colid_hard_0_2, ka_3_17, ka_3_19, rt_3_17, rt_3_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_0_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 0) (hardSlot096 0 3) = KWHardK2094.K2block094 0 h 0 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 0 3 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (3 : Fin 48) (30 : Fin 48) colid_hard_0_0 colid_hard_0_3, ka_3_30, st_3_6, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_0_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 0) (hardSlot096 0 4) = KWHardK2094.K2block094 0 h 0 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 0 4 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (3 : Fin 48) (36 : Fin 48) colid_hard_0_0 colid_hard_0_4, ka_3_36, st_3_12, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_0_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 0) (hardSlot096 0 5) = KWHardK2094.K2block094 0 h 0 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 0 5 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (3 : Fin 48) (40 : Fin 48) (44 : Fin 48) (1 : ℝ) (by decide) colid_hard_0_0 colid_hard_0_5, ka_3_40, ka_3_44, st_3_16, st_3_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 1) (hardSlot096 0 0) = KWHardK2094.K2block094 0 h 1 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 1 0 = (0:ℝ) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (9 : Fin 48) (3 : Fin 48) colid_hard_0_1 colid_hard_0_0, ka_9_3, rt_9_3, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 1) (hardSlot096 0 1) = KWHardK2094.K2block094 0 h 1 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 1 1 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (9 : Fin 48) (9 : Fin 48) colid_hard_0_1 colid_hard_0_1, ka_9_9, rt_9_9, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_1_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 1) (hardSlot096 0 2) = KWHardK2094.K2block094 0 h 1 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 1 2 = ((4:ℝ)*sq096 h + (4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (9 : Fin 48) (17 : Fin 48) (19 : Fin 48) (-1 : ℝ) (by decide) colid_hard_0_1 colid_hard_0_2, ka_9_17, ka_9_19, rt_9_17, rt_9_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_1_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 1) (hardSlot096 0 3) = KWHardK2094.K2block094 0 h 1 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 1 3 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (9 : Fin 48) (30 : Fin 48) colid_hard_0_1 colid_hard_0_3, ka_9_30, st_9_6, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_1_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 1) (hardSlot096 0 4) = KWHardK2094.K2block094 0 h 1 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 1 4 = ((-4:ℝ)) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (9 : Fin 48) (36 : Fin 48) colid_hard_0_1 colid_hard_0_4, ka_9_36, st_9_12, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_1_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 1) (hardSlot096 0 5) = KWHardK2094.K2block094 0 h 1 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 1 5 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (9 : Fin 48) (40 : Fin 48) (44 : Fin 48) (1 : ℝ) (by decide) colid_hard_0_1 colid_hard_0_5, ka_9_40, ka_9_44, st_9_16, st_9_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_2_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 2) (hardSlot096 0 0) = KWHardK2094.K2block094 0 h 2 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 2 0 = ((-4:ℝ)*h) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (17 : Fin 48) (19 : Fin 48) (-1 : ℝ) (3 : Fin 48) (by decide) colid_hard_0_2 colid_hard_0_0, ka_17_3, ka_19_3, rt_17_3, rt_19_3, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_2_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 2) (hardSlot096 0 1) = KWHardK2094.K2block094 0 h 2 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 2 1 = ((4:ℝ)*sq096 h + (4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (17 : Fin 48) (19 : Fin 48) (-1 : ℝ) (9 : Fin 48) (by decide) colid_hard_0_2 colid_hard_0_1, ka_17_9, ka_19_9, rt_17_9, rt_19_9, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_2_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 2) (hardSlot096 0 2) = KWHardK2094.K2block094 0 h 2 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 2 2 = ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (17 : Fin 48) (19 : Fin 48) (17 : Fin 48) (19 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_0_2 colid_hard_0_2, ka_17_17, ka_17_19, ka_19_17, ka_19_19, rt_17_17, rt_17_19, rt_19_17, rt_19_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_2_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 2) (hardSlot096 0 3) = KWHardK2094.K2block094 0 h 2 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 2 3 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (17 : Fin 48) (19 : Fin 48) (-1 : ℝ) (30 : Fin 48) (by decide) colid_hard_0_2 colid_hard_0_3, ka_17_30, ka_19_30, st_17_6, st_19_6, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_2_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 2) (hardSlot096 0 4) = KWHardK2094.K2block094 0 h 2 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 2 4 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (17 : Fin 48) (19 : Fin 48) (-1 : ℝ) (36 : Fin 48) (by decide) colid_hard_0_2 colid_hard_0_4, ka_17_36, ka_19_36, st_17_12, st_19_12, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_2_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 2) (hardSlot096 0 5) = KWHardK2094.K2block094 0 h 2 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 2 5 = ((-8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (17 : Fin 48) (19 : Fin 48) (40 : Fin 48) (44 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_0_2 colid_hard_0_5, ka_17_40, ka_17_44, ka_19_40, ka_19_44, st_17_16, st_17_20, st_19_16, st_19_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_3_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 3) (hardSlot096 0 0) = KWHardK2094.K2block094 0 h 3 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 3 0 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (30 : Fin 48) (3 : Fin 48) colid_hard_0_3 colid_hard_0_0, ka_30_3, st_6_3, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_3_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 3) (hardSlot096 0 1) = KWHardK2094.K2block094 0 h 3 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 3 1 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (30 : Fin 48) (9 : Fin 48) colid_hard_0_3 colid_hard_0_1, ka_30_9, st_6_9, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_3_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 3) (hardSlot096 0 2) = KWHardK2094.K2block094 0 h 3 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 3 2 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (30 : Fin 48) (17 : Fin 48) (19 : Fin 48) (-1 : ℝ) (by decide) colid_hard_0_3 colid_hard_0_2, ka_30_17, ka_30_19, st_6_17, st_6_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_3_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 3) (hardSlot096 0 3) = KWHardK2094.K2block094 0 h 3 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 3 3 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (30 : Fin 48) (30 : Fin 48) colid_hard_0_3 colid_hard_0_3, ka_30_30, rt_6_6, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_3_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 3) (hardSlot096 0 4) = KWHardK2094.K2block094 0 h 3 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 3 4 = (0:ℝ) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (30 : Fin 48) (36 : Fin 48) colid_hard_0_3 colid_hard_0_4, ka_30_36, rt_6_12, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_3_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 3) (hardSlot096 0 5) = KWHardK2094.K2block094 0 h 3 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 3 5 = ((4:ℝ)*h) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (30 : Fin 48) (40 : Fin 48) (44 : Fin 48) (1 : ℝ) (by decide) colid_hard_0_3 colid_hard_0_5, ka_30_40, ka_30_44, rt_6_16, rt_6_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_4_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 4) (hardSlot096 0 0) = KWHardK2094.K2block094 0 h 4 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 4 0 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (36 : Fin 48) (3 : Fin 48) colid_hard_0_4 colid_hard_0_0, ka_36_3, st_12_3, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_4_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 4) (hardSlot096 0 1) = KWHardK2094.K2block094 0 h 4 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 4 1 = ((-4:ℝ)) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (36 : Fin 48) (9 : Fin 48) colid_hard_0_4 colid_hard_0_1, ka_36_9, st_12_9, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_4_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 4) (hardSlot096 0 2) = KWHardK2094.K2block094 0 h 4 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 4 2 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (36 : Fin 48) (17 : Fin 48) (19 : Fin 48) (-1 : ℝ) (by decide) colid_hard_0_4 colid_hard_0_2, ka_36_17, ka_36_19, st_12_17, st_12_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_4_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 4) (hardSlot096 0 3) = KWHardK2094.K2block094 0 h 4 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 4 3 = (0:ℝ) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (36 : Fin 48) (30 : Fin 48) colid_hard_0_4 colid_hard_0_3, ka_36_30, rt_12_6, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_4_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 4) (hardSlot096 0 4) = KWHardK2094.K2block094 0 h 4 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 4 4 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (36 : Fin 48) (36 : Fin 48) colid_hard_0_4 colid_hard_0_4, ka_36_36, rt_12_12, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_4_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 4) (hardSlot096 0 5) = KWHardK2094.K2block094 0 h 4 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 4 5 = ((4:ℝ)*sq096 h + (4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (36 : Fin 48) (40 : Fin 48) (44 : Fin 48) (1 : ℝ) (by decide) colid_hard_0_4 colid_hard_0_5, ka_36_40, ka_36_44, rt_12_16, rt_12_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_5_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 5) (hardSlot096 0 0) = KWHardK2094.K2block094 0 h 5 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 5 0 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (40 : Fin 48) (44 : Fin 48) (1 : ℝ) (3 : Fin 48) (by decide) colid_hard_0_5 colid_hard_0_0, ka_40_3, ka_44_3, st_16_3, st_20_3, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_5_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 5) (hardSlot096 0 1) = KWHardK2094.K2block094 0 h 5 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 5 1 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (40 : Fin 48) (44 : Fin 48) (1 : ℝ) (9 : Fin 48) (by decide) colid_hard_0_5 colid_hard_0_1, ka_40_9, ka_44_9, st_16_9, st_20_9, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_5_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 5) (hardSlot096 0 2) = KWHardK2094.K2block094 0 h 5 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 5 2 = ((-8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (40 : Fin 48) (44 : Fin 48) (17 : Fin 48) (19 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_0_5 colid_hard_0_2, ka_40_17, ka_40_19, ka_44_17, ka_44_19, st_16_17, st_16_19, st_20_17, st_20_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_5_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 5) (hardSlot096 0 3) = KWHardK2094.K2block094 0 h 5 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 5 3 = ((4:ℝ)*h) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (40 : Fin 48) (44 : Fin 48) (1 : ℝ) (30 : Fin 48) (by decide) colid_hard_0_5 colid_hard_0_3, ka_40_30, ka_44_30, rt_16_6, rt_20_6, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_5_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 5) (hardSlot096 0 4) = KWHardK2094.K2block094 0 h 5 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 5 4 = ((4:ℝ)*sq096 h + (4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (40 : Fin 48) (44 : Fin 48) (1 : ℝ) (36 : Fin 48) (by decide) colid_hard_0_5 colid_hard_0_4, ka_40_36, ka_44_36, rt_16_12, rt_20_12, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_0_5_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 0 5) (hardSlot096 0 5) = KWHardK2094.K2block094 0 h 5 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 0 h 5 5 = ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (40 : Fin 48) (44 : Fin 48) (40 : Fin 48) (44 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_0_5 colid_hard_0_5, ka_40_40, ka_40_44, ka_44_40, ka_44_44, rt_16_16, rt_16_20, rt_20_16, rt_20_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 0) (hardSlot096 1 0) = KWHardK2094.K2block094 1 h 0 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 0 0 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (6 : Fin 48) (6 : Fin 48) colid_hard_1_0 colid_hard_1_0, ka_6_6, rt_6_6, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 0) (hardSlot096 1 1) = KWHardK2094.K2block094 1 h 0 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 0 1 = (0:ℝ) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (6 : Fin 48) (12 : Fin 48) colid_hard_1_0 colid_hard_1_1, ka_6_12, rt_6_12, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_0_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 0) (hardSlot096 1 2) = KWHardK2094.K2block094 1 h 0 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 0 2 = ((4:ℝ)*h) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (6 : Fin 48) (16 : Fin 48) (20 : Fin 48) (1 : ℝ) (by decide) colid_hard_1_0 colid_hard_1_2, ka_6_16, ka_6_20, rt_6_16, rt_6_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_0_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 0) (hardSlot096 1 3) = KWHardK2094.K2block094 1 h 0 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 0 3 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (6 : Fin 48) (27 : Fin 48) colid_hard_1_0 colid_hard_1_3, ka_6_27, st_6_3, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_0_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 0) (hardSlot096 1 4) = KWHardK2094.K2block094 1 h 0 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 0 4 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (6 : Fin 48) (33 : Fin 48) colid_hard_1_0 colid_hard_1_4, ka_6_33, st_6_9, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_0_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 0) (hardSlot096 1 5) = KWHardK2094.K2block094 1 h 0 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 0 5 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (6 : Fin 48) (41 : Fin 48) (43 : Fin 48) (-1 : ℝ) (by decide) colid_hard_1_0 colid_hard_1_5, ka_6_41, ka_6_43, st_6_17, st_6_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 1) (hardSlot096 1 0) = KWHardK2094.K2block094 1 h 1 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 1 0 = (0:ℝ) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (12 : Fin 48) (6 : Fin 48) colid_hard_1_1 colid_hard_1_0, ka_12_6, rt_12_6, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 1) (hardSlot096 1 1) = KWHardK2094.K2block094 1 h 1 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 1 1 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (12 : Fin 48) (12 : Fin 48) colid_hard_1_1 colid_hard_1_1, ka_12_12, rt_12_12, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_1_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 1) (hardSlot096 1 2) = KWHardK2094.K2block094 1 h 1 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 1 2 = ((4:ℝ)*sq096 h + (4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (12 : Fin 48) (16 : Fin 48) (20 : Fin 48) (1 : ℝ) (by decide) colid_hard_1_1 colid_hard_1_2, ka_12_16, ka_12_20, rt_12_16, rt_12_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_1_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 1) (hardSlot096 1 3) = KWHardK2094.K2block094 1 h 1 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 1 3 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (12 : Fin 48) (27 : Fin 48) colid_hard_1_1 colid_hard_1_3, ka_12_27, st_12_3, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_1_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 1) (hardSlot096 1 4) = KWHardK2094.K2block094 1 h 1 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 1 4 = ((4:ℝ)) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (12 : Fin 48) (33 : Fin 48) colid_hard_1_1 colid_hard_1_4, ka_12_33, st_12_9, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_1_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 1) (hardSlot096 1 5) = KWHardK2094.K2block094 1 h 1 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 1 5 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (12 : Fin 48) (41 : Fin 48) (43 : Fin 48) (-1 : ℝ) (by decide) colid_hard_1_1 colid_hard_1_5, ka_12_41, ka_12_43, st_12_17, st_12_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_2_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 2) (hardSlot096 1 0) = KWHardK2094.K2block094 1 h 2 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 2 0 = ((4:ℝ)*h) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (16 : Fin 48) (20 : Fin 48) (1 : ℝ) (6 : Fin 48) (by decide) colid_hard_1_2 colid_hard_1_0, ka_16_6, ka_20_6, rt_16_6, rt_20_6, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_2_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 2) (hardSlot096 1 1) = KWHardK2094.K2block094 1 h 2 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 2 1 = ((4:ℝ)*sq096 h + (4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (16 : Fin 48) (20 : Fin 48) (1 : ℝ) (12 : Fin 48) (by decide) colid_hard_1_2 colid_hard_1_1, ka_16_12, ka_20_12, rt_16_12, rt_20_12, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_2_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 2) (hardSlot096 1 2) = KWHardK2094.K2block094 1 h 2 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 2 2 = ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (16 : Fin 48) (20 : Fin 48) (16 : Fin 48) (20 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_1_2 colid_hard_1_2, ka_16_16, ka_16_20, ka_20_16, ka_20_20, rt_16_16, rt_16_20, rt_20_16, rt_20_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_2_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 2) (hardSlot096 1 3) = KWHardK2094.K2block094 1 h 2 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 2 3 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (16 : Fin 48) (20 : Fin 48) (1 : ℝ) (27 : Fin 48) (by decide) colid_hard_1_2 colid_hard_1_3, ka_16_27, ka_20_27, st_16_3, st_20_3, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_2_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 2) (hardSlot096 1 4) = KWHardK2094.K2block094 1 h 2 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 2 4 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (16 : Fin 48) (20 : Fin 48) (1 : ℝ) (33 : Fin 48) (by decide) colid_hard_1_2 colid_hard_1_4, ka_16_33, ka_20_33, st_16_9, st_20_9, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_2_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 2) (hardSlot096 1 5) = KWHardK2094.K2block094 1 h 2 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 2 5 = ((8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (16 : Fin 48) (20 : Fin 48) (41 : Fin 48) (43 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_1_2 colid_hard_1_5, ka_16_41, ka_16_43, ka_20_41, ka_20_43, st_16_17, st_16_19, st_20_17, st_20_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_3_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 3) (hardSlot096 1 0) = KWHardK2094.K2block094 1 h 3 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 3 0 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (27 : Fin 48) (6 : Fin 48) colid_hard_1_3 colid_hard_1_0, ka_27_6, st_3_6, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_3_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 3) (hardSlot096 1 1) = KWHardK2094.K2block094 1 h 3 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 3 1 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (27 : Fin 48) (12 : Fin 48) colid_hard_1_3 colid_hard_1_1, ka_27_12, st_3_12, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_3_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 3) (hardSlot096 1 2) = KWHardK2094.K2block094 1 h 3 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 3 2 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (27 : Fin 48) (16 : Fin 48) (20 : Fin 48) (1 : ℝ) (by decide) colid_hard_1_3 colid_hard_1_2, ka_27_16, ka_27_20, st_3_16, st_3_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_3_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 3) (hardSlot096 1 3) = KWHardK2094.K2block094 1 h 3 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 3 3 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (27 : Fin 48) (27 : Fin 48) colid_hard_1_3 colid_hard_1_3, ka_27_27, rt_3_3, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_3_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 3) (hardSlot096 1 4) = KWHardK2094.K2block094 1 h 3 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 3 4 = (0:ℝ) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (27 : Fin 48) (33 : Fin 48) colid_hard_1_3 colid_hard_1_4, ka_27_33, rt_3_9, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_3_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 3) (hardSlot096 1 5) = KWHardK2094.K2block094 1 h 3 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 3 5 = ((-4:ℝ)*h) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (27 : Fin 48) (41 : Fin 48) (43 : Fin 48) (-1 : ℝ) (by decide) colid_hard_1_3 colid_hard_1_5, ka_27_41, ka_27_43, rt_3_17, rt_3_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_4_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 4) (hardSlot096 1 0) = KWHardK2094.K2block094 1 h 4 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 4 0 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (33 : Fin 48) (6 : Fin 48) colid_hard_1_4 colid_hard_1_0, ka_33_6, st_9_6, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_4_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 4) (hardSlot096 1 1) = KWHardK2094.K2block094 1 h 4 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 4 1 = ((4:ℝ)) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (33 : Fin 48) (12 : Fin 48) colid_hard_1_4 colid_hard_1_1, ka_33_12, st_9_12, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_4_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 4) (hardSlot096 1 2) = KWHardK2094.K2block094 1 h 4 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 4 2 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (33 : Fin 48) (16 : Fin 48) (20 : Fin 48) (1 : ℝ) (by decide) colid_hard_1_4 colid_hard_1_2, ka_33_16, ka_33_20, st_9_16, st_9_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_4_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 4) (hardSlot096 1 3) = KWHardK2094.K2block094 1 h 4 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 4 3 = (0:ℝ) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (33 : Fin 48) (27 : Fin 48) colid_hard_1_4 colid_hard_1_3, ka_33_27, rt_9_3, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_4_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 4) (hardSlot096 1 4) = KWHardK2094.K2block094 1 h 4 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 4 4 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (33 : Fin 48) (33 : Fin 48) colid_hard_1_4 colid_hard_1_4, ka_33_33, rt_9_9, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_4_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 4) (hardSlot096 1 5) = KWHardK2094.K2block094 1 h 4 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 4 5 = ((4:ℝ)*sq096 h + (4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (33 : Fin 48) (41 : Fin 48) (43 : Fin 48) (-1 : ℝ) (by decide) colid_hard_1_4 colid_hard_1_5, ka_33_41, ka_33_43, rt_9_17, rt_9_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_5_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 5) (hardSlot096 1 0) = KWHardK2094.K2block094 1 h 5 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 5 0 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (41 : Fin 48) (43 : Fin 48) (-1 : ℝ) (6 : Fin 48) (by decide) colid_hard_1_5 colid_hard_1_0, ka_41_6, ka_43_6, st_17_6, st_19_6, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_5_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 5) (hardSlot096 1 1) = KWHardK2094.K2block094 1 h 5 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 5 1 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (41 : Fin 48) (43 : Fin 48) (-1 : ℝ) (12 : Fin 48) (by decide) colid_hard_1_5 colid_hard_1_1, ka_41_12, ka_43_12, st_17_12, st_19_12, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_5_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 5) (hardSlot096 1 2) = KWHardK2094.K2block094 1 h 5 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 5 2 = ((8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (41 : Fin 48) (43 : Fin 48) (16 : Fin 48) (20 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_1_5 colid_hard_1_2, ka_41_16, ka_41_20, ka_43_16, ka_43_20, st_17_16, st_17_20, st_19_16, st_19_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_5_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 5) (hardSlot096 1 3) = KWHardK2094.K2block094 1 h 5 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 5 3 = ((-4:ℝ)*h) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (41 : Fin 48) (43 : Fin 48) (-1 : ℝ) (27 : Fin 48) (by decide) colid_hard_1_5 colid_hard_1_3, ka_41_27, ka_43_27, rt_17_3, rt_19_3, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_5_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 5) (hardSlot096 1 4) = KWHardK2094.K2block094 1 h 5 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 5 4 = ((4:ℝ)*sq096 h + (4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (41 : Fin 48) (43 : Fin 48) (-1 : ℝ) (33 : Fin 48) (by decide) colid_hard_1_5 colid_hard_1_4, ka_41_33, ka_43_33, rt_17_9, rt_19_9, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_1_5_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 1 5) (hardSlot096 1 5) = KWHardK2094.K2block094 1 h 5 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 1 h 5 5 = ((8:ℝ) + (4:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (41 : Fin 48) (43 : Fin 48) (41 : Fin 48) (43 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_1_5 colid_hard_1_5, ka_41_41, ka_41_43, ka_43_41, ka_43_43, rt_17_17, rt_17_19, rt_19_17, rt_19_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 0) (hardSlot096 2 0) = KWHardK2094.K2block094 2 h 0 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 0 0 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (18 : Fin 48) (18 : Fin 48) colid_hard_2_0 colid_hard_2_0, ka_18_18, rt_18_18, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 0) (hardSlot096 2 1) = KWHardK2094.K2block094 2 h 0 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 0 1 = ((-4:ℝ)*h) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (18 : Fin 48) (4 : Fin 48) (8 : Fin 48) (1 : ℝ) (by decide) colid_hard_2_0 colid_hard_2_1, ka_18_4, ka_18_8, rt_18_4, rt_18_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_0_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 0) (hardSlot096 2 2) = KWHardK2094.K2block094 2 h 0 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 0 2 = ((4:ℝ)*sq096 h + (4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (18 : Fin 48) (10 : Fin 48) (14 : Fin 48) (-1 : ℝ) (by decide) colid_hard_2_0 colid_hard_2_2, ka_18_10, ka_18_14, rt_18_10, rt_18_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_0_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 0) (hardSlot096 2 3) = KWHardK2094.K2block094 2 h 0 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 0 3 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (18 : Fin 48) (39 : Fin 48) colid_hard_2_0 colid_hard_2_3, ka_18_39, st_18_15, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_0_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 0) (hardSlot096 2 4) = KWHardK2094.K2block094 2 h 0 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 0 4 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (18 : Fin 48) (29 : Fin 48) (31 : Fin 48) (-1 : ℝ) (by decide) colid_hard_2_0 colid_hard_2_4, ka_18_29, ka_18_31, st_18_5, st_18_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_0_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 0) (hardSlot096 2 5) = KWHardK2094.K2block094 2 h 0 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 0 5 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (18 : Fin 48) (35 : Fin 48) (37 : Fin 48) (1 : ℝ) (by decide) colid_hard_2_0 colid_hard_2_5, ka_18_35, ka_18_37, st_18_11, st_18_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 1) (hardSlot096 2 0) = KWHardK2094.K2block094 2 h 1 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 1 0 = ((-4:ℝ)*h) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (4 : Fin 48) (8 : Fin 48) (1 : ℝ) (18 : Fin 48) (by decide) colid_hard_2_1 colid_hard_2_0, ka_4_18, ka_8_18, rt_4_18, rt_8_18, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 1) (hardSlot096 2 1) = KWHardK2094.K2block094 2 h 1 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 1 1 = ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (4 : Fin 48) (8 : Fin 48) (4 : Fin 48) (8 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_2_1 colid_hard_2_1, ka_4_4, ka_4_8, ka_8_4, ka_8_8, rt_4_4, rt_4_8, rt_8_4, rt_8_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_1_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 1) (hardSlot096 2 2) = KWHardK2094.K2block094 2 h 1 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 1 2 = ((8:ℝ)*h^3*sq096 h + (-8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (4 : Fin 48) (8 : Fin 48) (10 : Fin 48) (14 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_2_1 colid_hard_2_2, ka_4_10, ka_4_14, ka_8_10, ka_8_14, rt_4_10, rt_4_14, rt_8_10, rt_8_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_1_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 1) (hardSlot096 2 3) = KWHardK2094.K2block094 2 h 1 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 1 3 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (4 : Fin 48) (8 : Fin 48) (1 : ℝ) (39 : Fin 48) (by decide) colid_hard_2_1 colid_hard_2_3, ka_4_39, ka_8_39, st_4_15, st_8_15, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_1_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 1) (hardSlot096 2 4) = KWHardK2094.K2block094 2 h 1 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 1 4 = ((8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (4 : Fin 48) (8 : Fin 48) (29 : Fin 48) (31 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_2_1 colid_hard_2_4, ka_4_29, ka_4_31, ka_8_29, ka_8_31, st_4_5, st_4_7, st_8_5, st_8_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_1_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 1) (hardSlot096 2 5) = KWHardK2094.K2block094 2 h 1 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 1 5 = (0:ℝ) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (4 : Fin 48) (8 : Fin 48) (35 : Fin 48) (37 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_2_1 colid_hard_2_5, ka_4_35, ka_4_37, ka_8_35, ka_8_37, st_4_11, st_4_13, st_8_11, st_8_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_2_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 2) (hardSlot096 2 0) = KWHardK2094.K2block094 2 h 2 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 2 0 = ((4:ℝ)*sq096 h + (4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (10 : Fin 48) (14 : Fin 48) (-1 : ℝ) (18 : Fin 48) (by decide) colid_hard_2_2 colid_hard_2_0, ka_10_18, ka_14_18, rt_10_18, rt_14_18, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_2_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 2) (hardSlot096 2 1) = KWHardK2094.K2block094 2 h 2 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 2 1 = ((8:ℝ)*h^3*sq096 h + (-8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (10 : Fin 48) (14 : Fin 48) (4 : Fin 48) (8 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_2_2 colid_hard_2_1, ka_10_4, ka_10_8, ka_14_4, ka_14_8, rt_10_4, rt_10_8, rt_14_4, rt_14_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_2_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 2) (hardSlot096 2 2) = KWHardK2094.K2block094 2 h 2 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 2 2 = ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (10 : Fin 48) (14 : Fin 48) (10 : Fin 48) (14 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_2_2 colid_hard_2_2, ka_10_10, ka_10_14, ka_14_10, ka_14_14, rt_10_10, rt_10_14, rt_14_10, rt_14_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_2_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 2) (hardSlot096 2 3) = KWHardK2094.K2block094 2 h 2 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 2 3 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (10 : Fin 48) (14 : Fin 48) (-1 : ℝ) (39 : Fin 48) (by decide) colid_hard_2_2 colid_hard_2_3, ka_10_39, ka_14_39, st_10_15, st_14_15, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_2_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 2) (hardSlot096 2 4) = KWHardK2094.K2block094 2 h 2 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 2 4 = (0:ℝ) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (10 : Fin 48) (14 : Fin 48) (29 : Fin 48) (31 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_2_2 colid_hard_2_4, ka_10_29, ka_10_31, ka_14_29, ka_14_31, st_10_5, st_10_7, st_14_5, st_14_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_2_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 2) (hardSlot096 2 5) = KWHardK2094.K2block094 2 h 2 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 2 5 = ((-8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (10 : Fin 48) (14 : Fin 48) (35 : Fin 48) (37 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_2_2 colid_hard_2_5, ka_10_35, ka_10_37, ka_14_35, ka_14_37, st_10_11, st_10_13, st_14_11, st_14_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_3_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 3) (hardSlot096 2 0) = KWHardK2094.K2block094 2 h 3 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 3 0 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (39 : Fin 48) (18 : Fin 48) colid_hard_2_3 colid_hard_2_0, ka_39_18, st_15_18, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_3_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 3) (hardSlot096 2 1) = KWHardK2094.K2block094 2 h 3 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 3 1 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (39 : Fin 48) (4 : Fin 48) (8 : Fin 48) (1 : ℝ) (by decide) colid_hard_2_3 colid_hard_2_1, ka_39_4, ka_39_8, st_15_4, st_15_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_3_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 3) (hardSlot096 2 2) = KWHardK2094.K2block094 2 h 3 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 3 2 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (39 : Fin 48) (10 : Fin 48) (14 : Fin 48) (-1 : ℝ) (by decide) colid_hard_2_3 colid_hard_2_2, ka_39_10, ka_39_14, st_15_10, st_15_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_3_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 3) (hardSlot096 2 3) = KWHardK2094.K2block094 2 h 3 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 3 3 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (39 : Fin 48) (39 : Fin 48) colid_hard_2_3 colid_hard_2_3, ka_39_39, rt_15_15, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_3_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 3) (hardSlot096 2 4) = KWHardK2094.K2block094 2 h 3 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 3 4 = ((4:ℝ)*h) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (39 : Fin 48) (29 : Fin 48) (31 : Fin 48) (-1 : ℝ) (by decide) colid_hard_2_3 colid_hard_2_4, ka_39_29, ka_39_31, rt_15_5, rt_15_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_3_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 3) (hardSlot096 2 5) = KWHardK2094.K2block094 2 h 3 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 3 5 = ((-4:ℝ)*sq096 h + (-4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (39 : Fin 48) (35 : Fin 48) (37 : Fin 48) (1 : ℝ) (by decide) colid_hard_2_3 colid_hard_2_5, ka_39_35, ka_39_37, rt_15_11, rt_15_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_4_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 4) (hardSlot096 2 0) = KWHardK2094.K2block094 2 h 4 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 4 0 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (29 : Fin 48) (31 : Fin 48) (-1 : ℝ) (18 : Fin 48) (by decide) colid_hard_2_4 colid_hard_2_0, ka_29_18, ka_31_18, st_5_18, st_7_18, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_4_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 4) (hardSlot096 2 1) = KWHardK2094.K2block094 2 h 4 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 4 1 = ((8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (29 : Fin 48) (31 : Fin 48) (4 : Fin 48) (8 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_2_4 colid_hard_2_1, ka_29_4, ka_29_8, ka_31_4, ka_31_8, st_5_4, st_5_8, st_7_4, st_7_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_4_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 4) (hardSlot096 2 2) = KWHardK2094.K2block094 2 h 4 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 4 2 = (0:ℝ) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (29 : Fin 48) (31 : Fin 48) (10 : Fin 48) (14 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_2_4 colid_hard_2_2, ka_29_10, ka_29_14, ka_31_10, ka_31_14, st_5_10, st_5_14, st_7_10, st_7_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_4_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 4) (hardSlot096 2 3) = KWHardK2094.K2block094 2 h 4 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 4 3 = ((4:ℝ)*h) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (29 : Fin 48) (31 : Fin 48) (-1 : ℝ) (39 : Fin 48) (by decide) colid_hard_2_4 colid_hard_2_3, ka_29_39, ka_31_39, rt_5_15, rt_7_15, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_4_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 4) (hardSlot096 2 4) = KWHardK2094.K2block094 2 h 4 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 4 4 = ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (29 : Fin 48) (31 : Fin 48) (29 : Fin 48) (31 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_2_4 colid_hard_2_4, ka_29_29, ka_29_31, ka_31_29, ka_31_31, rt_5_5, rt_5_7, rt_7_5, rt_7_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_4_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 4) (hardSlot096 2 5) = KWHardK2094.K2block094 2 h 4 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 4 5 = ((8:ℝ)*h^3*sq096 h + (-8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (29 : Fin 48) (31 : Fin 48) (35 : Fin 48) (37 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_2_4 colid_hard_2_5, ka_29_35, ka_29_37, ka_31_35, ka_31_37, rt_5_11, rt_5_13, rt_7_11, rt_7_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_5_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 5) (hardSlot096 2 0) = KWHardK2094.K2block094 2 h 5 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 5 0 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (35 : Fin 48) (37 : Fin 48) (1 : ℝ) (18 : Fin 48) (by decide) colid_hard_2_5 colid_hard_2_0, ka_35_18, ka_37_18, st_11_18, st_13_18, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_5_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 5) (hardSlot096 2 1) = KWHardK2094.K2block094 2 h 5 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 5 1 = (0:ℝ) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (35 : Fin 48) (37 : Fin 48) (4 : Fin 48) (8 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_2_5 colid_hard_2_1, ka_35_4, ka_35_8, ka_37_4, ka_37_8, st_11_4, st_11_8, st_13_4, st_13_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_5_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 5) (hardSlot096 2 2) = KWHardK2094.K2block094 2 h 5 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 5 2 = ((-8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (35 : Fin 48) (37 : Fin 48) (10 : Fin 48) (14 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_2_5 colid_hard_2_2, ka_35_10, ka_35_14, ka_37_10, ka_37_14, st_11_10, st_11_14, st_13_10, st_13_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_5_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 5) (hardSlot096 2 3) = KWHardK2094.K2block094 2 h 5 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 5 3 = ((-4:ℝ)*sq096 h + (-4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (35 : Fin 48) (37 : Fin 48) (1 : ℝ) (39 : Fin 48) (by decide) colid_hard_2_5 colid_hard_2_3, ka_35_39, ka_37_39, rt_11_15, rt_13_15, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_5_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 5) (hardSlot096 2 4) = KWHardK2094.K2block094 2 h 5 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 5 4 = ((8:ℝ)*h^3*sq096 h + (-8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (35 : Fin 48) (37 : Fin 48) (29 : Fin 48) (31 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_2_5 colid_hard_2_4, ka_35_29, ka_35_31, ka_37_29, ka_37_31, rt_11_5, rt_11_7, rt_13_5, rt_13_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_2_5_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 2 5) (hardSlot096 2 5) = KWHardK2094.K2block094 2 h 5 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 2 h 5 5 = ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (35 : Fin 48) (37 : Fin 48) (35 : Fin 48) (37 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_2_5 colid_hard_2_5, ka_35_35, ka_35_37, ka_37_35, ka_37_37, rt_11_11, rt_11_13, rt_13_11, rt_13_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 0) (hardSlot096 3 0) = KWHardK2094.K2block094 3 h 0 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 0 0 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (15 : Fin 48) (15 : Fin 48) colid_hard_3_0 colid_hard_3_0, ka_15_15, rt_15_15, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 0) (hardSlot096 3 1) = KWHardK2094.K2block094 3 h 0 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 0 1 = ((4:ℝ)*h) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (15 : Fin 48) (5 : Fin 48) (7 : Fin 48) (-1 : ℝ) (by decide) colid_hard_3_0 colid_hard_3_1, ka_15_5, ka_15_7, rt_15_5, rt_15_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_0_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 0) (hardSlot096 3 2) = KWHardK2094.K2block094 3 h 0 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 0 2 = ((-4:ℝ)*sq096 h + (-4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (15 : Fin 48) (11 : Fin 48) (13 : Fin 48) (1 : ℝ) (by decide) colid_hard_3_0 colid_hard_3_2, ka_15_11, ka_15_13, rt_15_11, rt_15_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_0_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 0) (hardSlot096 3 3) = KWHardK2094.K2block094 3 h 0 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 0 3 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (15 : Fin 48) (42 : Fin 48) colid_hard_3_0 colid_hard_3_3, ka_15_42, st_15_18, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_0_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 0) (hardSlot096 3 4) = KWHardK2094.K2block094 3 h 0 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 0 4 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (15 : Fin 48) (28 : Fin 48) (32 : Fin 48) (1 : ℝ) (by decide) colid_hard_3_0 colid_hard_3_4, ka_15_28, ka_15_32, st_15_4, st_15_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_0_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 0) (hardSlot096 3 5) = KWHardK2094.K2block094 3 h 0 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 0 5 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (15 : Fin 48) (34 : Fin 48) (38 : Fin 48) (-1 : ℝ) (by decide) colid_hard_3_0 colid_hard_3_5, ka_15_34, ka_15_38, st_15_10, st_15_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 1) (hardSlot096 3 0) = KWHardK2094.K2block094 3 h 1 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 1 0 = ((4:ℝ)*h) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (5 : Fin 48) (7 : Fin 48) (-1 : ℝ) (15 : Fin 48) (by decide) colid_hard_3_1 colid_hard_3_0, ka_5_15, ka_7_15, rt_5_15, rt_7_15, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 1) (hardSlot096 3 1) = KWHardK2094.K2block094 3 h 1 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 1 1 = ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (5 : Fin 48) (7 : Fin 48) (5 : Fin 48) (7 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_3_1 colid_hard_3_1, ka_5_5, ka_5_7, ka_7_5, ka_7_7, rt_5_5, rt_5_7, rt_7_5, rt_7_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_1_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 1) (hardSlot096 3 2) = KWHardK2094.K2block094 3 h 1 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 1 2 = ((8:ℝ)*h^3*sq096 h + (-8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (5 : Fin 48) (7 : Fin 48) (11 : Fin 48) (13 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_3_1 colid_hard_3_2, ka_5_11, ka_5_13, ka_7_11, ka_7_13, rt_5_11, rt_5_13, rt_7_11, rt_7_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_1_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 1) (hardSlot096 3 3) = KWHardK2094.K2block094 3 h 1 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 1 3 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (5 : Fin 48) (7 : Fin 48) (-1 : ℝ) (42 : Fin 48) (by decide) colid_hard_3_1 colid_hard_3_3, ka_5_42, ka_7_42, st_5_18, st_7_18, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_1_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 1) (hardSlot096 3 4) = KWHardK2094.K2block094 3 h 1 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 1 4 = ((-8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (5 : Fin 48) (7 : Fin 48) (28 : Fin 48) (32 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_3_1 colid_hard_3_4, ka_5_28, ka_5_32, ka_7_28, ka_7_32, st_5_4, st_5_8, st_7_4, st_7_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_1_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 1) (hardSlot096 3 5) = KWHardK2094.K2block094 3 h 1 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 1 5 = (0:ℝ) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (5 : Fin 48) (7 : Fin 48) (34 : Fin 48) (38 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_3_1 colid_hard_3_5, ka_5_34, ka_5_38, ka_7_34, ka_7_38, st_5_10, st_5_14, st_7_10, st_7_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_2_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 2) (hardSlot096 3 0) = KWHardK2094.K2block094 3 h 2 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 2 0 = ((-4:ℝ)*sq096 h + (-4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (11 : Fin 48) (13 : Fin 48) (1 : ℝ) (15 : Fin 48) (by decide) colid_hard_3_2 colid_hard_3_0, ka_11_15, ka_13_15, rt_11_15, rt_13_15, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_2_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 2) (hardSlot096 3 1) = KWHardK2094.K2block094 3 h 2 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 2 1 = ((8:ℝ)*h^3*sq096 h + (-8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (11 : Fin 48) (13 : Fin 48) (5 : Fin 48) (7 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_3_2 colid_hard_3_1, ka_11_5, ka_11_7, ka_13_5, ka_13_7, rt_11_5, rt_11_7, rt_13_5, rt_13_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_2_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 2) (hardSlot096 3 2) = KWHardK2094.K2block094 3 h 2 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 2 2 = ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (11 : Fin 48) (13 : Fin 48) (11 : Fin 48) (13 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_3_2 colid_hard_3_2, ka_11_11, ka_11_13, ka_13_11, ka_13_13, rt_11_11, rt_11_13, rt_13_11, rt_13_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_2_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 2) (hardSlot096 3 3) = KWHardK2094.K2block094 3 h 2 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 2 3 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (11 : Fin 48) (13 : Fin 48) (1 : ℝ) (42 : Fin 48) (by decide) colid_hard_3_2 colid_hard_3_3, ka_11_42, ka_13_42, st_11_18, st_13_18, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_2_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 2) (hardSlot096 3 4) = KWHardK2094.K2block094 3 h 2 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 2 4 = (0:ℝ) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (11 : Fin 48) (13 : Fin 48) (28 : Fin 48) (32 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_3_2 colid_hard_3_4, ka_11_28, ka_11_32, ka_13_28, ka_13_32, st_11_4, st_11_8, st_13_4, st_13_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_2_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 2) (hardSlot096 3 5) = KWHardK2094.K2block094 3 h 2 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 2 5 = ((8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (11 : Fin 48) (13 : Fin 48) (34 : Fin 48) (38 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_3_2 colid_hard_3_5, ka_11_34, ka_11_38, ka_13_34, ka_13_38, st_11_10, st_11_14, st_13_10, st_13_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_3_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 3) (hardSlot096 3 0) = KWHardK2094.K2block094 3 h 3 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 3 0 = (0:ℝ) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (42 : Fin 48) (15 : Fin 48) colid_hard_3_3 colid_hard_3_0, ka_42_15, st_18_15, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_3_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 3) (hardSlot096 3 1) = KWHardK2094.K2block094 3 h 3 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 3 1 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (42 : Fin 48) (5 : Fin 48) (7 : Fin 48) (-1 : ℝ) (by decide) colid_hard_3_3 colid_hard_3_1, ka_42_5, ka_42_7, st_18_5, st_18_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_3_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 3) (hardSlot096 3 2) = KWHardK2094.K2block094 3 h 3 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 3 2 = (0:ℝ) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (42 : Fin 48) (11 : Fin 48) (13 : Fin 48) (1 : ℝ) (by decide) colid_hard_3_3 colid_hard_3_2, ka_42_11, ka_42_13, st_18_11, st_18_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_3_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 3) (hardSlot096 3 3) = KWHardK2094.K2block094 3 h 3 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 3 3 = ((2:ℝ) + (2:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (42 : Fin 48) (42 : Fin 48) colid_hard_3_3 colid_hard_3_3, ka_42_42, rt_18_18, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_3_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 3) (hardSlot096 3 4) = KWHardK2094.K2block094 3 h 3 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 3 4 = ((-4:ℝ)*h) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (42 : Fin 48) (28 : Fin 48) (32 : Fin 48) (1 : ℝ) (by decide) colid_hard_3_3 colid_hard_3_4, ka_42_28, ka_42_32, rt_18_4, rt_18_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_3_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 3) (hardSlot096 3 5) = KWHardK2094.K2block094 3 h 3 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 3 5 = ((4:ℝ)*sq096 h + (4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_sp (KtabAsm097 h) _ _ (42 : Fin 48) (34 : Fin 48) (38 : Fin 48) (-1 : ℝ) (by decide) colid_hard_3_3 colid_hard_3_5, ka_42_34, ka_42_38, rt_18_10, rt_18_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_4_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 4) (hardSlot096 3 0) = KWHardK2094.K2block094 3 h 4 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 4 0 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (28 : Fin 48) (32 : Fin 48) (1 : ℝ) (15 : Fin 48) (by decide) colid_hard_3_4 colid_hard_3_0, ka_28_15, ka_32_15, st_4_15, st_8_15, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_4_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 4) (hardSlot096 3 1) = KWHardK2094.K2block094 3 h 4 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 4 1 = ((-8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (28 : Fin 48) (32 : Fin 48) (5 : Fin 48) (7 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_3_4 colid_hard_3_1, ka_28_5, ka_28_7, ka_32_5, ka_32_7, st_4_5, st_4_7, st_8_5, st_8_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_4_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 4) (hardSlot096 3 2) = KWHardK2094.K2block094 3 h 4 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 4 2 = (0:ℝ) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (28 : Fin 48) (32 : Fin 48) (11 : Fin 48) (13 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_3_4 colid_hard_3_2, ka_28_11, ka_28_13, ka_32_11, ka_32_13, st_4_11, st_4_13, st_8_11, st_8_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_4_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 4) (hardSlot096 3 3) = KWHardK2094.K2block094 3 h 4 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 4 3 = ((-4:ℝ)*h) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (28 : Fin 48) (32 : Fin 48) (1 : ℝ) (42 : Fin 48) (by decide) colid_hard_3_4 colid_hard_3_3, ka_28_42, ka_32_42, rt_4_18, rt_8_18, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_4_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 4) (hardSlot096 3 4) = KWHardK2094.K2block094 3 h 4 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 4 4 = ((4:ℝ) + (12:ℝ)*h^2 + (-16:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (28 : Fin 48) (32 : Fin 48) (28 : Fin 48) (32 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_3_4 colid_hard_3_4, ka_28_28, ka_28_32, ka_32_28, ka_32_32, rt_4_4, rt_4_8, rt_8_4, rt_8_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_4_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 4) (hardSlot096 3 5) = KWHardK2094.K2block094 3 h 4 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 4 5 = ((8:ℝ)*h^3*sq096 h + (-8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (28 : Fin 48) (32 : Fin 48) (34 : Fin 48) (38 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_3_4 colid_hard_3_5, ka_28_34, ka_28_38, ka_32_34, ka_32_38, rt_4_10, rt_4_14, rt_8_10, rt_8_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_5_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 5) (hardSlot096 3 0) = KWHardK2094.K2block094 3 h 5 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 5 0 = (0:ℝ) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (34 : Fin 48) (38 : Fin 48) (-1 : ℝ) (15 : Fin 48) (by decide) colid_hard_3_5 colid_hard_3_0, ka_34_15, ka_38_15, st_10_15, st_14_15, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_5_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 5) (hardSlot096 3 1) = KWHardK2094.K2block094 3 h 5 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 5 1 = (0:ℝ) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (34 : Fin 48) (38 : Fin 48) (5 : Fin 48) (7 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_3_5 colid_hard_3_1, ka_34_5, ka_34_7, ka_38_5, ka_38_7, st_10_5, st_10_7, st_14_5, st_14_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_5_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 5) (hardSlot096 3 2) = KWHardK2094.K2block094 3 h 5 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 5 2 = ((8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (34 : Fin 48) (38 : Fin 48) (11 : Fin 48) (13 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_3_5 colid_hard_3_2, ka_34_11, ka_34_13, ka_38_11, ka_38_13, st_10_11, st_10_13, st_14_11, st_14_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_5_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 5) (hardSlot096 3 3) = KWHardK2094.K2block094 3 h 5 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 5 3 = ((4:ℝ)*sq096 h + (4:ℝ)*h^2*sq096 h) / (h^2) := rfl
  rw [Kc_ps (KtabAsm097 h) _ _ (34 : Fin 48) (38 : Fin 48) (-1 : ℝ) (42 : Fin 48) (by decide) colid_hard_3_5 colid_hard_3_3, ka_34_42, ka_38_42, rt_10_18, rt_14_18, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_5_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 5) (hardSlot096 3 4) = KWHardK2094.K2block094 3 h 5 4 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 5 4 = ((8:ℝ)*h^3*sq096 h + (-8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (34 : Fin 48) (38 : Fin 48) (28 : Fin 48) (32 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_hard_3_5 colid_hard_3_4, ka_34_28, ka_34_32, ka_38_28, ka_38_32, rt_10_4, rt_10_8, rt_14_4, rt_14_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_hard_3_5_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (hardSlot096 3 5) (hardSlot096 3 5) = KWHardK2094.K2block094 3 h 5 5 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWHardK2094.K2block094 3 h 5 5 = ((8:ℝ) + (2:ℝ)*h^2 + (8:ℝ)*h^4 + (-8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (34 : Fin 48) (38 : Fin 48) (34 : Fin 48) (38 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_hard_3_5 colid_hard_3_5, ka_34_34, ka_34_38, ka_38_34, ka_38_38, rt_10_10, rt_10_14, rt_14_10, rt_14_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_0_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 0 0) (pairSlot096 0 0) = KWRemaining095.K2pair095 0 h 0 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 0 h 0 0 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (0 : Fin 48) (0 : Fin 48) colid_pair_0_0 colid_pair_0_0, ka_0_0, rt_0_0, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_0_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 0 0) (pairSlot096 0 1) = KWRemaining095.K2pair095 0 h 0 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 0 h 0 1 = ((4:ℝ)) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (0 : Fin 48) (45 : Fin 48) colid_pair_0_0 colid_pair_0_1, ka_0_45, st_0_21, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_0_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 0 1) (pairSlot096 0 0) = KWRemaining095.K2pair095 0 h 1 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 0 h 1 0 = ((4:ℝ)) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (45 : Fin 48) (0 : Fin 48) colid_pair_0_1 colid_pair_0_0, ka_45_0, st_21_0, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_0_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 0 1) (pairSlot096 0 1) = KWRemaining095.K2pair095 0 h 1 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 0 h 1 1 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (45 : Fin 48) (45 : Fin 48) colid_pair_0_1 colid_pair_0_1, ka_45_45, rt_21_21, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_1_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 1 0) (pairSlot096 1 0) = KWRemaining095.K2pair095 1 h 0 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 1 h 0 0 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (21 : Fin 48) (21 : Fin 48) colid_pair_1_0 colid_pair_1_0, ka_21_21, rt_21_21, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_1_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 1 0) (pairSlot096 1 1) = KWRemaining095.K2pair095 1 h 0 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 1 h 0 1 = ((-4:ℝ)) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (21 : Fin 48) (24 : Fin 48) colid_pair_1_0 colid_pair_1_1, ka_21_24, st_21_0, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_1_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 1 1) (pairSlot096 1 0) = KWRemaining095.K2pair095 1 h 1 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 1 h 1 0 = ((-4:ℝ)) / (sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (24 : Fin 48) (21 : Fin 48) colid_pair_1_1 colid_pair_1_0, ka_24_21, st_0_21, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_1_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 1 1) (pairSlot096 1 1) = KWRemaining095.K2pair095 1 h 1 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 1 h 1 1 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*sq096 h^2) := rfl
  rw [Kc_ss (KtabAsm097 h) _ _ (24 : Fin 48) (24 : Fin 48) colid_pair_1_1 colid_pair_1_1, ka_24_24, rt_0_0, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_2_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 2 0) (pairSlot096 2 0) = KWRemaining095.K2pair095 2 h 0 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 2 h 0 0 = ((4:ℝ) + (10:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (1 : Fin 48) (23 : Fin 48) (1 : Fin 48) (23 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_pair_2_0 colid_pair_2_0, ka_1_1, ka_1_23, ka_23_1, ka_23_23, rt_1_1, rt_1_23, rt_23_1, rt_23_23, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_2_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 2 0) (pairSlot096 2 1) = KWRemaining095.K2pair095 2 h 0 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 2 h 0 1 = ((-8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (1 : Fin 48) (23 : Fin 48) (26 : Fin 48) (46 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_pair_2_0 colid_pair_2_1, ka_1_26, ka_1_46, ka_23_26, ka_23_46, st_1_2, st_1_22, st_23_2, st_23_22, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_2_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 2 1) (pairSlot096 2 0) = KWRemaining095.K2pair095 2 h 1 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 2 h 1 0 = ((-8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (26 : Fin 48) (46 : Fin 48) (1 : Fin 48) (23 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_pair_2_1 colid_pair_2_0, ka_26_1, ka_26_23, ka_46_1, ka_46_23, st_2_1, st_2_23, st_22_1, st_22_23, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_2_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 2 1) (pairSlot096 2 1) = KWRemaining095.K2pair095 2 h 1 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 2 h 1 1 = ((4:ℝ) + (10:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (26 : Fin 48) (46 : Fin 48) (26 : Fin 48) (46 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_pair_2_1 colid_pair_2_1, ka_26_26, ka_26_46, ka_46_26, ka_46_46, rt_2_2, rt_2_22, rt_22_2, rt_22_22, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_3_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 3 0) (pairSlot096 3 0) = KWRemaining095.K2pair095 3 h 0 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 3 h 0 0 = ((4:ℝ) + (18:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (1 : Fin 48) (23 : Fin 48) (1 : Fin 48) (23 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_pair_3_0 colid_pair_3_0, ka_1_1, ka_1_23, ka_23_1, ka_23_23, rt_1_1, rt_1_23, rt_23_1, rt_23_23, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_3_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 3 0) (pairSlot096 3 1) = KWRemaining095.K2pair095 3 h 0 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 3 h 0 1 = ((16:ℝ) + (-8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (1 : Fin 48) (23 : Fin 48) (26 : Fin 48) (46 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_pair_3_0 colid_pair_3_1, ka_1_26, ka_1_46, ka_23_26, ka_23_46, st_1_2, st_1_22, st_23_2, st_23_22, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_3_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 3 1) (pairSlot096 3 0) = KWRemaining095.K2pair095 3 h 1 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 3 h 1 0 = ((16:ℝ) + (-8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (26 : Fin 48) (46 : Fin 48) (1 : Fin 48) (23 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_pair_3_1 colid_pair_3_0, ka_26_1, ka_26_23, ka_46_1, ka_46_23, st_2_1, st_2_23, st_22_1, st_22_23, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_3_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 3 1) (pairSlot096 3 1) = KWRemaining095.K2pair095 3 h 1 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 3 h 1 1 = ((4:ℝ) + (18:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (26 : Fin 48) (46 : Fin 48) (26 : Fin 48) (46 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_pair_3_1 colid_pair_3_1, ka_26_26, ka_26_46, ka_46_26, ka_46_46, rt_2_2, rt_2_22, rt_22_2, rt_22_22, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_4_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 4 0) (pairSlot096 4 0) = KWRemaining095.K2pair095 4 h 0 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 4 h 0 0 = ((4:ℝ) + (18:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (2 : Fin 48) (22 : Fin 48) (2 : Fin 48) (22 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_pair_4_0 colid_pair_4_0, ka_2_2, ka_2_22, ka_22_2, ka_22_22, rt_2_2, rt_2_22, rt_22_2, rt_22_22, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_4_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 4 0) (pairSlot096 4 1) = KWRemaining095.K2pair095 4 h 0 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 4 h 0 1 = ((-16:ℝ) + (8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (2 : Fin 48) (22 : Fin 48) (25 : Fin 48) (47 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_pair_4_0 colid_pair_4_1, ka_2_25, ka_2_47, ka_22_25, ka_22_47, st_2_1, st_2_23, st_22_1, st_22_23, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_4_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 4 1) (pairSlot096 4 0) = KWRemaining095.K2pair095 4 h 1 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 4 h 1 0 = ((-16:ℝ) + (8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (25 : Fin 48) (47 : Fin 48) (2 : Fin 48) (22 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_pair_4_1 colid_pair_4_0, ka_25_2, ka_25_22, ka_47_2, ka_47_22, st_1_2, st_1_22, st_23_2, st_23_22, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_4_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 4 1) (pairSlot096 4 1) = KWRemaining095.K2pair095 4 h 1 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 4 h 1 1 = ((4:ℝ) + (18:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (25 : Fin 48) (47 : Fin 48) (25 : Fin 48) (47 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_pair_4_1 colid_pair_4_1, ka_25_25, ka_25_47, ka_47_25, ka_47_47, rt_1_1, rt_1_23, rt_23_1, rt_23_23, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_5_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 5 0) (pairSlot096 5 0) = KWRemaining095.K2pair095 5 h 0 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 5 h 0 0 = ((4:ℝ) + (10:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (2 : Fin 48) (22 : Fin 48) (2 : Fin 48) (22 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_pair_5_0 colid_pair_5_0, ka_2_2, ka_2_22, ka_22_2, ka_22_22, rt_2_2, rt_2_22, rt_22_2, rt_22_22, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_5_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 5 0) (pairSlot096 5 1) = KWRemaining095.K2pair095 5 h 0 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 5 h 0 1 = ((8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (2 : Fin 48) (22 : Fin 48) (25 : Fin 48) (47 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_pair_5_0 colid_pair_5_1, ka_2_25, ka_2_47, ka_22_25, ka_22_47, st_2_1, st_2_23, st_22_1, st_22_23, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_5_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 5 1) (pairSlot096 5 0) = KWRemaining095.K2pair095 5 h 1 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 5 h 1 0 = ((8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (25 : Fin 48) (47 : Fin 48) (2 : Fin 48) (22 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_pair_5_1 colid_pair_5_0, ka_25_2, ka_25_22, ka_47_2, ka_47_22, st_1_2, st_1_22, st_23_2, st_23_22, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_5_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 5 1) (pairSlot096 5 1) = KWRemaining095.K2pair095 5 h 1 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 5 h 1 1 = ((4:ℝ) + (10:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (25 : Fin 48) (47 : Fin 48) (25 : Fin 48) (47 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_pair_5_1 colid_pair_5_1, ka_25_25, ka_25_47, ka_47_25, ka_47_47, rt_1_1, rt_1_23, rt_23_1, rt_23_23, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_6_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 6 0) (pairSlot096 6 0) = KWRemaining095.K2pair095 6 h 0 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 6 h 0 0 = ((20:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (17 : Fin 48) (19 : Fin 48) (17 : Fin 48) (19 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_pair_6_0 colid_pair_6_0, ka_17_17, ka_17_19, ka_19_17, ka_19_19, rt_17_17, rt_17_19, rt_19_17, rt_19_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_6_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 6 0) (pairSlot096 6 1) = KWRemaining095.K2pair095 6 h 0 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 6 h 0 1 = ((-8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (17 : Fin 48) (19 : Fin 48) (40 : Fin 48) (44 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_pair_6_0 colid_pair_6_1, ka_17_40, ka_17_44, ka_19_40, ka_19_44, st_17_16, st_17_20, st_19_16, st_19_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_6_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 6 1) (pairSlot096 6 0) = KWRemaining095.K2pair095 6 h 1 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 6 h 1 0 = ((-8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (40 : Fin 48) (44 : Fin 48) (17 : Fin 48) (19 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_pair_6_1 colid_pair_6_0, ka_40_17, ka_40_19, ka_44_17, ka_44_19, st_16_17, st_16_19, st_20_17, st_20_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_6_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 6 1) (pairSlot096 6 1) = KWRemaining095.K2pair095 6 h 1 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 6 h 1 1 = ((20:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (40 : Fin 48) (44 : Fin 48) (40 : Fin 48) (44 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_pair_6_1 colid_pair_6_1, ka_40_40, ka_40_44, ka_44_40, ka_44_44, rt_16_16, rt_16_20, rt_20_16, rt_20_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_7_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 7 0) (pairSlot096 7 0) = KWRemaining095.K2pair095 7 h 0 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 7 h 0 0 = ((20:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (16 : Fin 48) (20 : Fin 48) (16 : Fin 48) (20 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_pair_7_0 colid_pair_7_0, ka_16_16, ka_16_20, ka_20_16, ka_20_20, rt_16_16, rt_16_20, rt_20_16, rt_20_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_7_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 7 0) (pairSlot096 7 1) = KWRemaining095.K2pair095 7 h 0 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 7 h 0 1 = ((8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (16 : Fin 48) (20 : Fin 48) (41 : Fin 48) (43 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_pair_7_0 colid_pair_7_1, ka_16_41, ka_16_43, ka_20_41, ka_20_43, st_16_17, st_16_19, st_20_17, st_20_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_7_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 7 1) (pairSlot096 7 0) = KWRemaining095.K2pair095 7 h 1 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 7 h 1 0 = ((8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (41 : Fin 48) (43 : Fin 48) (16 : Fin 48) (20 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_pair_7_1 colid_pair_7_0, ka_41_16, ka_41_20, ka_43_16, ka_43_20, st_17_16, st_17_20, st_19_16, st_19_20, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_pair_7_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (pairSlot096 7 1) (pairSlot096 7 1) = KWRemaining095.K2pair095 7 h 1 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2pair095 7 h 1 1 = ((20:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (41 : Fin 48) (43 : Fin 48) (41 : Fin 48) (43 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_pair_7_1 colid_pair_7_1, ka_41_41, ka_41_43, ka_43_41, ka_43_43, rt_17_17, rt_17_19, rt_19_17, rt_19_19, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 0) (quartSlot096 0 0) = KWRemaining095.K2quartet095 0 h 0 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 0 0 = ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (4 : Fin 48) (8 : Fin 48) (4 : Fin 48) (8 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_0_0 colid_quart_0_0, ka_4_4, ka_4_8, ka_8_4, ka_8_8, rt_4_4, rt_4_8, rt_8_4, rt_8_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 0) (quartSlot096 0 1) = KWRemaining095.K2quartet095 0 h 0 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 0 1 = ((-8:ℝ)*h^3*sq096 h + (8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (4 : Fin 48) (8 : Fin 48) (10 : Fin 48) (14 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_0_0 colid_quart_0_1, ka_4_10, ka_4_14, ka_8_10, ka_8_14, rt_4_10, rt_4_14, rt_8_10, rt_8_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_0_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 0) (quartSlot096 0 2) = KWRemaining095.K2quartet095 0 h 0 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 0 2 = ((8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (4 : Fin 48) (8 : Fin 48) (29 : Fin 48) (31 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_0_0 colid_quart_0_2, ka_4_29, ka_4_31, ka_8_29, ka_8_31, st_4_5, st_4_7, st_8_5, st_8_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_0_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 0) (quartSlot096 0 3) = KWRemaining095.K2quartet095 0 h 0 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 0 3 = ((0:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (4 : Fin 48) (8 : Fin 48) (35 : Fin 48) (37 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_0_0 colid_quart_0_3, ka_4_35, ka_4_37, ka_8_35, ka_8_37, st_4_11, st_4_13, st_8_11, st_8_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 1) (quartSlot096 0 0) = KWRemaining095.K2quartet095 0 h 1 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 1 0 = ((-8:ℝ)*h^3*sq096 h + (8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (10 : Fin 48) (14 : Fin 48) (4 : Fin 48) (8 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_0_1 colid_quart_0_0, ka_10_4, ka_10_8, ka_14_4, ka_14_8, rt_10_4, rt_10_8, rt_14_4, rt_14_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 1) (quartSlot096 0 1) = KWRemaining095.K2quartet095 0 h 1 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 1 1 = ((26:ℝ)*h^2 + (-24:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (10 : Fin 48) (14 : Fin 48) (10 : Fin 48) (14 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_0_1 colid_quart_0_1, ka_10_10, ka_10_14, ka_14_10, ka_14_14, rt_10_10, rt_10_14, rt_14_10, rt_14_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_1_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 1) (quartSlot096 0 2) = KWRemaining095.K2quartet095 0 h 1 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 1 2 = ((0:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (10 : Fin 48) (14 : Fin 48) (29 : Fin 48) (31 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_0_1 colid_quart_0_2, ka_10_29, ka_10_31, ka_14_29, ka_14_31, st_10_5, st_10_7, st_14_5, st_14_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_1_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 1) (quartSlot096 0 3) = KWRemaining095.K2quartet095 0 h 1 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 1 3 = ((16:ℝ) + (-8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (10 : Fin 48) (14 : Fin 48) (35 : Fin 48) (37 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_0_1 colid_quart_0_3, ka_10_35, ka_10_37, ka_14_35, ka_14_37, st_10_11, st_10_13, st_14_11, st_14_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_2_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 2) (quartSlot096 0 0) = KWRemaining095.K2quartet095 0 h 2 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 2 0 = ((8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (29 : Fin 48) (31 : Fin 48) (4 : Fin 48) (8 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_0_2 colid_quart_0_0, ka_29_4, ka_29_8, ka_31_4, ka_31_8, st_5_4, st_5_8, st_7_4, st_7_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_2_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 2) (quartSlot096 0 1) = KWRemaining095.K2quartet095 0 h 2 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 2 1 = ((0:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (29 : Fin 48) (31 : Fin 48) (10 : Fin 48) (14 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_0_2 colid_quart_0_1, ka_29_10, ka_29_14, ka_31_10, ka_31_14, st_5_10, st_5_14, st_7_10, st_7_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_2_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 2) (quartSlot096 0 2) = KWRemaining095.K2quartet095 0 h 2 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 2 2 = ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (29 : Fin 48) (31 : Fin 48) (29 : Fin 48) (31 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_0_2 colid_quart_0_2, ka_29_29, ka_29_31, ka_31_29, ka_31_31, rt_5_5, rt_5_7, rt_7_5, rt_7_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_2_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 2) (quartSlot096 0 3) = KWRemaining095.K2quartet095 0 h 2 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 2 3 = ((-8:ℝ)*h^3*sq096 h + (8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (29 : Fin 48) (31 : Fin 48) (35 : Fin 48) (37 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_0_2 colid_quart_0_3, ka_29_35, ka_29_37, ka_31_35, ka_31_37, rt_5_11, rt_5_13, rt_7_11, rt_7_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_3_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 3) (quartSlot096 0 0) = KWRemaining095.K2quartet095 0 h 3 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 3 0 = ((0:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (35 : Fin 48) (37 : Fin 48) (4 : Fin 48) (8 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_0_3 colid_quart_0_0, ka_35_4, ka_35_8, ka_37_4, ka_37_8, st_11_4, st_11_8, st_13_4, st_13_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_3_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 3) (quartSlot096 0 1) = KWRemaining095.K2quartet095 0 h 3 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 3 1 = ((16:ℝ) + (-8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (35 : Fin 48) (37 : Fin 48) (10 : Fin 48) (14 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_0_3 colid_quart_0_1, ka_35_10, ka_35_14, ka_37_10, ka_37_14, st_11_10, st_11_14, st_13_10, st_13_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_3_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 3) (quartSlot096 0 2) = KWRemaining095.K2quartet095 0 h 3 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 3 2 = ((-8:ℝ)*h^3*sq096 h + (8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (35 : Fin 48) (37 : Fin 48) (29 : Fin 48) (31 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_0_3 colid_quart_0_2, ka_35_29, ka_35_31, ka_37_29, ka_37_31, rt_11_5, rt_11_7, rt_13_5, rt_13_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_0_3_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 0 3) (quartSlot096 0 3) = KWRemaining095.K2quartet095 0 h 3 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 0 h 3 3 = ((26:ℝ)*h^2 + (-24:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (35 : Fin 48) (37 : Fin 48) (35 : Fin 48) (37 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_0_3 colid_quart_0_3, ka_35_35, ka_35_37, ka_37_35, ka_37_37, rt_11_11, rt_11_13, rt_13_11, rt_13_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 0) (quartSlot096 1 0) = KWRemaining095.K2quartet095 1 h 0 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 0 0 = ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (5 : Fin 48) (7 : Fin 48) (5 : Fin 48) (7 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_1_0 colid_quart_1_0, ka_5_5, ka_5_7, ka_7_5, ka_7_7, rt_5_5, rt_5_7, rt_7_5, rt_7_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 0) (quartSlot096 1 1) = KWRemaining095.K2quartet095 1 h 0 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 0 1 = ((-8:ℝ)*h^3*sq096 h + (8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (5 : Fin 48) (7 : Fin 48) (11 : Fin 48) (13 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_1_0 colid_quart_1_1, ka_5_11, ka_5_13, ka_7_11, ka_7_13, rt_5_11, rt_5_13, rt_7_11, rt_7_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_0_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 0) (quartSlot096 1 2) = KWRemaining095.K2quartet095 1 h 0 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 0 2 = ((-8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (5 : Fin 48) (7 : Fin 48) (28 : Fin 48) (32 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_1_0 colid_quart_1_2, ka_5_28, ka_5_32, ka_7_28, ka_7_32, st_5_4, st_5_8, st_7_4, st_7_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_0_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 0) (quartSlot096 1 3) = KWRemaining095.K2quartet095 1 h 0 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 0 3 = ((0:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (5 : Fin 48) (7 : Fin 48) (34 : Fin 48) (38 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_1_0 colid_quart_1_3, ka_5_34, ka_5_38, ka_7_34, ka_7_38, st_5_10, st_5_14, st_7_10, st_7_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 1) (quartSlot096 1 0) = KWRemaining095.K2quartet095 1 h 1 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 1 0 = ((-8:ℝ)*h^3*sq096 h + (8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (11 : Fin 48) (13 : Fin 48) (5 : Fin 48) (7 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_1_1 colid_quart_1_0, ka_11_5, ka_11_7, ka_13_5, ka_13_7, rt_11_5, rt_11_7, rt_13_5, rt_13_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 1) (quartSlot096 1 1) = KWRemaining095.K2quartet095 1 h 1 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 1 1 = ((26:ℝ)*h^2 + (-24:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (11 : Fin 48) (13 : Fin 48) (11 : Fin 48) (13 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_1_1 colid_quart_1_1, ka_11_11, ka_11_13, ka_13_11, ka_13_13, rt_11_11, rt_11_13, rt_13_11, rt_13_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_1_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 1) (quartSlot096 1 2) = KWRemaining095.K2quartet095 1 h 1 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 1 2 = ((0:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (11 : Fin 48) (13 : Fin 48) (28 : Fin 48) (32 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_1_1 colid_quart_1_2, ka_11_28, ka_11_32, ka_13_28, ka_13_32, st_11_4, st_11_8, st_13_4, st_13_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_1_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 1) (quartSlot096 1 3) = KWRemaining095.K2quartet095 1 h 1 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 1 3 = ((-16:ℝ) + (8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (11 : Fin 48) (13 : Fin 48) (34 : Fin 48) (38 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_1_1 colid_quart_1_3, ka_11_34, ka_11_38, ka_13_34, ka_13_38, st_11_10, st_11_14, st_13_10, st_13_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_2_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 2) (quartSlot096 1 0) = KWRemaining095.K2quartet095 1 h 2 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 2 0 = ((-8:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (28 : Fin 48) (32 : Fin 48) (5 : Fin 48) (7 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_1_2 colid_quart_1_0, ka_28_5, ka_28_7, ka_32_5, ka_32_7, st_4_5, st_4_7, st_8_5, st_8_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_2_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 2) (quartSlot096 1 1) = KWRemaining095.K2quartet095 1 h 2 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 2 1 = ((0:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (28 : Fin 48) (32 : Fin 48) (11 : Fin 48) (13 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_1_2 colid_quart_1_1, ka_28_11, ka_28_13, ka_32_11, ka_32_13, st_4_11, st_4_13, st_8_11, st_8_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_2_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 2) (quartSlot096 1 2) = KWRemaining095.K2quartet095 1 h 2 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 2 2 = ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (28 : Fin 48) (32 : Fin 48) (28 : Fin 48) (32 : Fin 48) (-1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_1_2 colid_quart_1_2, ka_28_28, ka_28_32, ka_32_28, ka_32_32, rt_4_4, rt_4_8, rt_8_4, rt_8_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_2_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 2) (quartSlot096 1 3) = KWRemaining095.K2quartet095 1 h 2 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 2 3 = ((-8:ℝ)*h^3*sq096 h + (8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (28 : Fin 48) (32 : Fin 48) (34 : Fin 48) (38 : Fin 48) (-1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_1_2 colid_quart_1_3, ka_28_34, ka_28_38, ka_32_34, ka_32_38, rt_4_10, rt_4_14, rt_8_10, rt_8_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_3_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 3) (quartSlot096 1 0) = KWRemaining095.K2quartet095 1 h 3 0 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 3 0 = ((0:ℝ)) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (34 : Fin 48) (38 : Fin 48) (5 : Fin 48) (7 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_1_3 colid_quart_1_0, ka_34_5, ka_34_7, ka_38_5, ka_38_7, st_10_5, st_10_7, st_14_5, st_14_7, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_3_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 3) (quartSlot096 1 1) = KWRemaining095.K2quartet095 1 h 3 1 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 3 1 = ((-16:ℝ) + (8:ℝ)*h^2) / (sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (34 : Fin 48) (38 : Fin 48) (11 : Fin 48) (13 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_1_3 colid_quart_1_1, ka_34_11, ka_34_13, ka_38_11, ka_38_13, st_10_11, st_10_13, st_14_11, st_14_13, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_3_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 3) (quartSlot096 1 2) = KWRemaining095.K2quartet095 1 h 3 2 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 3 2 = ((-8:ℝ)*h^3*sq096 h + (8:ℝ)*h^5*sq096 h) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (34 : Fin 48) (38 : Fin 48) (28 : Fin 48) (32 : Fin 48) (1 : ℝ) (-1 : ℝ) (by decide) (by decide) colid_quart_1_3 colid_quart_1_2, ka_34_28, ka_34_32, ka_38_28, ka_38_32, rt_10_4, rt_10_8, rt_14_4, rt_14_8, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

theorem restr_quart_1_3_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (KtabAsm097 h) (quartSlot096 1 3) (quartSlot096 1 3) = KWRemaining095.K2quartet095 1 h 3 3 := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hhne : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrhs : KWRemaining095.K2quartet095 1 h 3 3 = ((26:ℝ)*h^2 + (-24:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*sq096 h^2) := rfl
  rw [Kc_pp (KtabAsm097 h) _ _ (34 : Fin 48) (38 : Fin 48) (34 : Fin 48) (38 : Fin 48) (1 : ℝ) (1 : ℝ) (by decide) (by decide) colid_quart_1_3 colid_quart_1_3, ka_34_34, ka_34_38, ka_38_34, ka_38_38, rt_10_10, rt_10_14, rt_14_10, rt_14_14, hrhs]
  field_simp
  all_goals first
    | ring1
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring_nf;
       try simp only [sp2 h hpos, sp3 h hpos, sp4 h hpos, sp5 h hpos, sp6 h hpos, sp7 h hpos, sp8 h hpos, sp9 h hpos, sp10 h hpos, sp11 h hpos, sp12 h hpos, sp13 h hpos, sp14 h hpos, sp15 h hpos, sp16 h hpos, sp17 h hpos, sp18 h hpos, sp19 h hpos, sp20 h hpos, sp21 h hpos, sp22 h hpos, sp23 h hpos, sp24 h hpos, sp25 h hpos, sp26 h hpos, sp27 h hpos, sp28 h hpos, sp29 h hpos, sp30 h hpos, sp31 h hpos, sp32 h hpos, spm h hpos]; ring1)
    | (ring_nf; nlinarith [sp2 h hpos, sq_nonneg h, sq_nonneg (sq096 h)])

end KWRestr097

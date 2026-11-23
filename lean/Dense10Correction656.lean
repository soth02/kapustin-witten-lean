import Dense10Data656
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysUnit557Dense10Polynomial656

noncomputable def Cq (l : Fin 8) (i j : Fin 48) : ℚ :=
  ∑ g : Fin 8, if i.val ∈ idx g ∧ j.val ∈ idx g then
    ((((raw g).getD l.val []).getD ((idx g).idxOf i.val) []).getD
      ((idx g).idxOf j.val) 0)
  else 0

theorem cast_ite (p : Prop) [Decidable p] (a b : ℚ) :
    ((if p then a else b : ℚ) : ℝ) = if p then (a : ℝ) else (b : ℝ) := by
  split_ifs <;> rfl

theorem Cj_cast (l : Fin 8) (i j : Fin 48) : Cj l i j = (Cq l i j : ℝ) := by
  unfold Cj Cq
  push_cast
  simp only [cast_ite, Rat.cast_zero]

theorem A_symm (z : ℝ) (i j : Fin 48) : A48 z i j = A48 z j i := by
  have hc : ∀ l : Fin 8, Cj l i j = Cj l j i :=
    fun l => CPhysUnit557ConcreteCorrection239Values.literal_concrete_correction_values.2.1 l i j
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hc]


set_option maxHeartbeats 800000 in
theorem cq_10_0 : ∀ j : Fin 48, Cq 0 10 j = (if j = 1 then (-4141 / 500000 : ℚ) else 0) + (if j = 5 then (-4141 / 500000 : ℚ) else 0) + (if j = 10 then (4859 / 250000 : ℚ) else 0) + (if j = 15 then (-20653 / 500000 : ℚ) else 0) + (if j = 20 then (-4859 / 250000 : ℚ) else 0) + (if j = 26 then (-4141 / 500000 : ℚ) else 0) + (if j = 28 then (4141 / 500000 : ℚ) else 0) + (if j = 35 then (4859 / 250000 : ℚ) else 0) + (if j = 36 then (20653 / 500000 : ℚ) else 0) + (if j = 43 then (4859 / 250000 : ℚ) else 0) := by
  decide +kernel

theorem cj_10_0 (j : Fin 48) : Cj 0 10 j = (if j = 1 then (-4141 / 500000 : ℝ) else 0) + (if j = 5 then (-4141 / 500000 : ℝ) else 0) + (if j = 10 then (4859 / 250000 : ℝ) else 0) + (if j = 15 then (-20653 / 500000 : ℝ) else 0) + (if j = 20 then (-4859 / 250000 : ℝ) else 0) + (if j = 26 then (-4141 / 500000 : ℝ) else 0) + (if j = 28 then (4141 / 500000 : ℝ) else 0) + (if j = 35 then (4859 / 250000 : ℝ) else 0) + (if j = 36 then (20653 / 500000 : ℝ) else 0) + (if j = 43 then (4859 / 250000 : ℝ) else 0) := by
  rw [Cj_cast, cq_10_0]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

set_option maxHeartbeats 800000 in
theorem cq_10_1 : ∀ j : Fin 48, Cq 1 10 j = (if j = 1 then (-3469 / 1000000 : ℚ) else 0) + (if j = 5 then (-3469 / 1000000 : ℚ) else 0) + (if j = 10 then (1243 / 125000 : ℚ) else 0) + (if j = 15 then (-21171 / 1000000 : ℚ) else 0) + (if j = 20 then (-1243 / 125000 : ℚ) else 0) + (if j = 26 then (-3469 / 1000000 : ℚ) else 0) + (if j = 28 then (3469 / 1000000 : ℚ) else 0) + (if j = 35 then (1243 / 125000 : ℚ) else 0) + (if j = 36 then (21171 / 1000000 : ℚ) else 0) + (if j = 43 then (1243 / 125000 : ℚ) else 0) := by
  decide +kernel

theorem cj_10_1 (j : Fin 48) : Cj 1 10 j = (if j = 1 then (-3469 / 1000000 : ℝ) else 0) + (if j = 5 then (-3469 / 1000000 : ℝ) else 0) + (if j = 10 then (1243 / 125000 : ℝ) else 0) + (if j = 15 then (-21171 / 1000000 : ℝ) else 0) + (if j = 20 then (-1243 / 125000 : ℝ) else 0) + (if j = 26 then (-3469 / 1000000 : ℝ) else 0) + (if j = 28 then (3469 / 1000000 : ℝ) else 0) + (if j = 35 then (1243 / 125000 : ℝ) else 0) + (if j = 36 then (21171 / 1000000 : ℝ) else 0) + (if j = 43 then (1243 / 125000 : ℝ) else 0) := by
  rw [Cj_cast, cq_10_1]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

set_option maxHeartbeats 800000 in
theorem cq_10_2 : ∀ j : Fin 48, Cq 2 10 j = (if j = 1 then (303 / 200000 : ℚ) else 0) + (if j = 5 then (303 / 200000 : ℚ) else 0) + (if j = 10 then (-2141 / 500000 : ℚ) else 0) + (if j = 15 then (9099 / 1000000 : ℚ) else 0) + (if j = 20 then (2141 / 500000 : ℚ) else 0) + (if j = 26 then (303 / 200000 : ℚ) else 0) + (if j = 28 then (-303 / 200000 : ℚ) else 0) + (if j = 35 then (-2141 / 500000 : ℚ) else 0) + (if j = 36 then (-9099 / 1000000 : ℚ) else 0) + (if j = 43 then (-2141 / 500000 : ℚ) else 0) := by
  decide +kernel

theorem cj_10_2 (j : Fin 48) : Cj 2 10 j = (if j = 1 then (303 / 200000 : ℝ) else 0) + (if j = 5 then (303 / 200000 : ℝ) else 0) + (if j = 10 then (-2141 / 500000 : ℝ) else 0) + (if j = 15 then (9099 / 1000000 : ℝ) else 0) + (if j = 20 then (2141 / 500000 : ℝ) else 0) + (if j = 26 then (303 / 200000 : ℝ) else 0) + (if j = 28 then (-303 / 200000 : ℝ) else 0) + (if j = 35 then (-2141 / 500000 : ℝ) else 0) + (if j = 36 then (-9099 / 1000000 : ℝ) else 0) + (if j = 43 then (-2141 / 500000 : ℝ) else 0) := by
  rw [Cj_cast, cq_10_2]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

set_option maxHeartbeats 800000 in
theorem cq_10_3 : ∀ j : Fin 48, Cq 3 10 j = (if j = 1 then (-7 / 15625 : ℚ) else 0) + (if j = 5 then (-7 / 15625 : ℚ) else 0) + (if j = 10 then (319 / 250000 : ℚ) else 0) + (if j = 15 then (-2707 / 1000000 : ℚ) else 0) + (if j = 20 then (-319 / 250000 : ℚ) else 0) + (if j = 26 then (-7 / 15625 : ℚ) else 0) + (if j = 28 then (7 / 15625 : ℚ) else 0) + (if j = 35 then (319 / 250000 : ℚ) else 0) + (if j = 36 then (2707 / 1000000 : ℚ) else 0) + (if j = 43 then (319 / 250000 : ℚ) else 0) := by
  decide +kernel

theorem cj_10_3 (j : Fin 48) : Cj 3 10 j = (if j = 1 then (-7 / 15625 : ℝ) else 0) + (if j = 5 then (-7 / 15625 : ℝ) else 0) + (if j = 10 then (319 / 250000 : ℝ) else 0) + (if j = 15 then (-2707 / 1000000 : ℝ) else 0) + (if j = 20 then (-319 / 250000 : ℝ) else 0) + (if j = 26 then (-7 / 15625 : ℝ) else 0) + (if j = 28 then (7 / 15625 : ℝ) else 0) + (if j = 35 then (319 / 250000 : ℝ) else 0) + (if j = 36 then (2707 / 1000000 : ℝ) else 0) + (if j = 43 then (319 / 250000 : ℝ) else 0) := by
  rw [Cj_cast, cq_10_3]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

set_option maxHeartbeats 800000 in
theorem cq_10_4 : ∀ j : Fin 48, Cq 4 10 j = (if j = 1 then (59 / 500000 : ℚ) else 0) + (if j = 5 then (59 / 500000 : ℚ) else 0) + (if j = 10 then (-341 / 1000000 : ℚ) else 0) + (if j = 15 then (361 / 500000 : ℚ) else 0) + (if j = 20 then (341 / 1000000 : ℚ) else 0) + (if j = 26 then (59 / 500000 : ℚ) else 0) + (if j = 28 then (-59 / 500000 : ℚ) else 0) + (if j = 35 then (-341 / 1000000 : ℚ) else 0) + (if j = 36 then (-361 / 500000 : ℚ) else 0) + (if j = 43 then (-341 / 1000000 : ℚ) else 0) := by
  decide +kernel

theorem cj_10_4 (j : Fin 48) : Cj 4 10 j = (if j = 1 then (59 / 500000 : ℝ) else 0) + (if j = 5 then (59 / 500000 : ℝ) else 0) + (if j = 10 then (-341 / 1000000 : ℝ) else 0) + (if j = 15 then (361 / 500000 : ℝ) else 0) + (if j = 20 then (341 / 1000000 : ℝ) else 0) + (if j = 26 then (59 / 500000 : ℝ) else 0) + (if j = 28 then (-59 / 500000 : ℝ) else 0) + (if j = 35 then (-341 / 1000000 : ℝ) else 0) + (if j = 36 then (-361 / 500000 : ℝ) else 0) + (if j = 43 then (-341 / 1000000 : ℝ) else 0) := by
  rw [Cj_cast, cq_10_4]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

set_option maxHeartbeats 800000 in
theorem cq_10_5 : ∀ j : Fin 48, Cq 5 10 j = (if j = 1 then (-3 / 100000 : ℚ) else 0) + (if j = 5 then (-3 / 100000 : ℚ) else 0) + (if j = 10 then (87 / 1000000 : ℚ) else 0) + (if j = 15 then (-37 / 200000 : ℚ) else 0) + (if j = 20 then (-87 / 1000000 : ℚ) else 0) + (if j = 26 then (-3 / 100000 : ℚ) else 0) + (if j = 28 then (3 / 100000 : ℚ) else 0) + (if j = 35 then (87 / 1000000 : ℚ) else 0) + (if j = 36 then (37 / 200000 : ℚ) else 0) + (if j = 43 then (87 / 1000000 : ℚ) else 0) := by
  decide +kernel

theorem cj_10_5 (j : Fin 48) : Cj 5 10 j = (if j = 1 then (-3 / 100000 : ℝ) else 0) + (if j = 5 then (-3 / 100000 : ℝ) else 0) + (if j = 10 then (87 / 1000000 : ℝ) else 0) + (if j = 15 then (-37 / 200000 : ℝ) else 0) + (if j = 20 then (-87 / 1000000 : ℝ) else 0) + (if j = 26 then (-3 / 100000 : ℝ) else 0) + (if j = 28 then (3 / 100000 : ℝ) else 0) + (if j = 35 then (87 / 1000000 : ℝ) else 0) + (if j = 36 then (37 / 200000 : ℝ) else 0) + (if j = 43 then (87 / 1000000 : ℝ) else 0) := by
  rw [Cj_cast, cq_10_5]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

set_option maxHeartbeats 800000 in
theorem cq_10_6 : ∀ j : Fin 48, Cq 6 10 j = (if j = 1 then (7 / 1000000 : ℚ) else 0) + (if j = 5 then (7 / 1000000 : ℚ) else 0) + (if j = 10 then (-11 / 500000 : ℚ) else 0) + (if j = 15 then (23 / 500000 : ℚ) else 0) + (if j = 20 then (11 / 500000 : ℚ) else 0) + (if j = 26 then (7 / 1000000 : ℚ) else 0) + (if j = 28 then (-7 / 1000000 : ℚ) else 0) + (if j = 35 then (-11 / 500000 : ℚ) else 0) + (if j = 36 then (-23 / 500000 : ℚ) else 0) + (if j = 43 then (-11 / 500000 : ℚ) else 0) := by
  decide +kernel

theorem cj_10_6 (j : Fin 48) : Cj 6 10 j = (if j = 1 then (7 / 1000000 : ℝ) else 0) + (if j = 5 then (7 / 1000000 : ℝ) else 0) + (if j = 10 then (-11 / 500000 : ℝ) else 0) + (if j = 15 then (23 / 500000 : ℝ) else 0) + (if j = 20 then (11 / 500000 : ℝ) else 0) + (if j = 26 then (7 / 1000000 : ℝ) else 0) + (if j = 28 then (-7 / 1000000 : ℝ) else 0) + (if j = 35 then (-11 / 500000 : ℝ) else 0) + (if j = 36 then (-23 / 500000 : ℝ) else 0) + (if j = 43 then (-11 / 500000 : ℝ) else 0) := by
  rw [Cj_cast, cq_10_6]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

set_option maxHeartbeats 800000 in
theorem cq_10_7 : ∀ j : Fin 48, Cq 7 10 j = (if j = 1 then (-1 / 500000 : ℚ) else 0) + (if j = 5 then (-1 / 500000 : ℚ) else 0) + (if j = 10 then (3 / 500000 : ℚ) else 0) + (if j = 15 then (-3 / 250000 : ℚ) else 0) + (if j = 20 then (-3 / 500000 : ℚ) else 0) + (if j = 26 then (-1 / 500000 : ℚ) else 0) + (if j = 28 then (1 / 500000 : ℚ) else 0) + (if j = 35 then (3 / 500000 : ℚ) else 0) + (if j = 36 then (3 / 250000 : ℚ) else 0) + (if j = 43 then (3 / 500000 : ℚ) else 0) := by
  decide +kernel

theorem cj_10_7 (j : Fin 48) : Cj 7 10 j = (if j = 1 then (-1 / 500000 : ℝ) else 0) + (if j = 5 then (-1 / 500000 : ℝ) else 0) + (if j = 10 then (3 / 500000 : ℝ) else 0) + (if j = 15 then (-3 / 250000 : ℝ) else 0) + (if j = 20 then (-3 / 500000 : ℝ) else 0) + (if j = 26 then (-1 / 500000 : ℝ) else 0) + (if j = 28 then (1 / 500000 : ℝ) else 0) + (if j = 35 then (3 / 500000 : ℝ) else 0) + (if j = 36 then (3 / 250000 : ℝ) else 0) + (if j = 43 then (3 / 500000 : ℝ) else 0) := by
  rw [Cj_cast, cq_10_7]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

theorem a_10 (z : ℝ) (j : Fin 48) : A48 z 10 j = ((e z) ^ 0 * (d z) ^ 7) * ((if j = 1 then (-4141 / 500000 : ℝ) else 0) + (if j = 5 then (-4141 / 500000 : ℝ) else 0) + (if j = 10 then (4859 / 250000 : ℝ) else 0) + (if j = 15 then (-20653 / 500000 : ℝ) else 0) + (if j = 20 then (-4859 / 250000 : ℝ) else 0) + (if j = 26 then (-4141 / 500000 : ℝ) else 0) + (if j = 28 then (4141 / 500000 : ℝ) else 0) + (if j = 35 then (4859 / 250000 : ℝ) else 0) + (if j = 36 then (20653 / 500000 : ℝ) else 0) + (if j = 43 then (4859 / 250000 : ℝ) else 0)) + ((e z) ^ 1 * (d z) ^ 6) * ((if j = 1 then (-3469 / 1000000 : ℝ) else 0) + (if j = 5 then (-3469 / 1000000 : ℝ) else 0) + (if j = 10 then (1243 / 125000 : ℝ) else 0) + (if j = 15 then (-21171 / 1000000 : ℝ) else 0) + (if j = 20 then (-1243 / 125000 : ℝ) else 0) + (if j = 26 then (-3469 / 1000000 : ℝ) else 0) + (if j = 28 then (3469 / 1000000 : ℝ) else 0) + (if j = 35 then (1243 / 125000 : ℝ) else 0) + (if j = 36 then (21171 / 1000000 : ℝ) else 0) + (if j = 43 then (1243 / 125000 : ℝ) else 0)) + ((e z) ^ 2 * (d z) ^ 5) * ((if j = 1 then (303 / 200000 : ℝ) else 0) + (if j = 5 then (303 / 200000 : ℝ) else 0) + (if j = 10 then (-2141 / 500000 : ℝ) else 0) + (if j = 15 then (9099 / 1000000 : ℝ) else 0) + (if j = 20 then (2141 / 500000 : ℝ) else 0) + (if j = 26 then (303 / 200000 : ℝ) else 0) + (if j = 28 then (-303 / 200000 : ℝ) else 0) + (if j = 35 then (-2141 / 500000 : ℝ) else 0) + (if j = 36 then (-9099 / 1000000 : ℝ) else 0) + (if j = 43 then (-2141 / 500000 : ℝ) else 0)) + ((e z) ^ 3 * (d z) ^ 4) * ((if j = 1 then (-7 / 15625 : ℝ) else 0) + (if j = 5 then (-7 / 15625 : ℝ) else 0) + (if j = 10 then (319 / 250000 : ℝ) else 0) + (if j = 15 then (-2707 / 1000000 : ℝ) else 0) + (if j = 20 then (-319 / 250000 : ℝ) else 0) + (if j = 26 then (-7 / 15625 : ℝ) else 0) + (if j = 28 then (7 / 15625 : ℝ) else 0) + (if j = 35 then (319 / 250000 : ℝ) else 0) + (if j = 36 then (2707 / 1000000 : ℝ) else 0) + (if j = 43 then (319 / 250000 : ℝ) else 0)) + ((e z) ^ 4 * (d z) ^ 3) * ((if j = 1 then (59 / 500000 : ℝ) else 0) + (if j = 5 then (59 / 500000 : ℝ) else 0) + (if j = 10 then (-341 / 1000000 : ℝ) else 0) + (if j = 15 then (361 / 500000 : ℝ) else 0) + (if j = 20 then (341 / 1000000 : ℝ) else 0) + (if j = 26 then (59 / 500000 : ℝ) else 0) + (if j = 28 then (-59 / 500000 : ℝ) else 0) + (if j = 35 then (-341 / 1000000 : ℝ) else 0) + (if j = 36 then (-361 / 500000 : ℝ) else 0) + (if j = 43 then (-341 / 1000000 : ℝ) else 0)) + ((e z) ^ 5 * (d z) ^ 2) * ((if j = 1 then (-3 / 100000 : ℝ) else 0) + (if j = 5 then (-3 / 100000 : ℝ) else 0) + (if j = 10 then (87 / 1000000 : ℝ) else 0) + (if j = 15 then (-37 / 200000 : ℝ) else 0) + (if j = 20 then (-87 / 1000000 : ℝ) else 0) + (if j = 26 then (-3 / 100000 : ℝ) else 0) + (if j = 28 then (3 / 100000 : ℝ) else 0) + (if j = 35 then (87 / 1000000 : ℝ) else 0) + (if j = 36 then (37 / 200000 : ℝ) else 0) + (if j = 43 then (87 / 1000000 : ℝ) else 0)) + ((e z) ^ 6 * (d z) ^ 1) * ((if j = 1 then (7 / 1000000 : ℝ) else 0) + (if j = 5 then (7 / 1000000 : ℝ) else 0) + (if j = 10 then (-11 / 500000 : ℝ) else 0) + (if j = 15 then (23 / 500000 : ℝ) else 0) + (if j = 20 then (11 / 500000 : ℝ) else 0) + (if j = 26 then (7 / 1000000 : ℝ) else 0) + (if j = 28 then (-7 / 1000000 : ℝ) else 0) + (if j = 35 then (-11 / 500000 : ℝ) else 0) + (if j = 36 then (-23 / 500000 : ℝ) else 0) + (if j = 43 then (-11 / 500000 : ℝ) else 0)) + ((e z) ^ 7 * (d z) ^ 0) * ((if j = 1 then (-1 / 500000 : ℝ) else 0) + (if j = 5 then (-1 / 500000 : ℝ) else 0) + (if j = 10 then (3 / 500000 : ℝ) else 0) + (if j = 15 then (-3 / 250000 : ℝ) else 0) + (if j = 20 then (-3 / 500000 : ℝ) else 0) + (if j = 26 then (-1 / 500000 : ℝ) else 0) + (if j = 28 then (1 / 500000 : ℝ) else 0) + (if j = 35 then (3 / 500000 : ℝ) else 0) + (if j = 36 then (3 / 250000 : ℝ) else 0) + (if j = 43 then (3 / 500000 : ℝ) else 0)) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, cj_10_0, cj_10_1, cj_10_2, cj_10_3, cj_10_4, cj_10_5, cj_10_6, cj_10_7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

theorem bp_10 (z : ℝ) (j : Fin 48) : B48 z 10 j = (2 * 0 * (e z) ^ 0 * (d z) ^ 8) * ((if j = 1 then (-4141 / 500000 : ℝ) else 0) + (if j = 5 then (-4141 / 500000 : ℝ) else 0) + (if j = 10 then (4859 / 250000 : ℝ) else 0) + (if j = 15 then (-20653 / 500000 : ℝ) else 0) + (if j = 20 then (-4859 / 250000 : ℝ) else 0) + (if j = 26 then (-4141 / 500000 : ℝ) else 0) + (if j = 28 then (4141 / 500000 : ℝ) else 0) + (if j = 35 then (4859 / 250000 : ℝ) else 0) + (if j = 36 then (20653 / 500000 : ℝ) else 0) + (if j = 43 then (4859 / 250000 : ℝ) else 0)) + (2 * 1 * (e z) ^ 0 * (d z) ^ 7) * ((if j = 1 then (-3469 / 1000000 : ℝ) else 0) + (if j = 5 then (-3469 / 1000000 : ℝ) else 0) + (if j = 10 then (1243 / 125000 : ℝ) else 0) + (if j = 15 then (-21171 / 1000000 : ℝ) else 0) + (if j = 20 then (-1243 / 125000 : ℝ) else 0) + (if j = 26 then (-3469 / 1000000 : ℝ) else 0) + (if j = 28 then (3469 / 1000000 : ℝ) else 0) + (if j = 35 then (1243 / 125000 : ℝ) else 0) + (if j = 36 then (21171 / 1000000 : ℝ) else 0) + (if j = 43 then (1243 / 125000 : ℝ) else 0)) + (2 * 2 * (e z) ^ 1 * (d z) ^ 6) * ((if j = 1 then (303 / 200000 : ℝ) else 0) + (if j = 5 then (303 / 200000 : ℝ) else 0) + (if j = 10 then (-2141 / 500000 : ℝ) else 0) + (if j = 15 then (9099 / 1000000 : ℝ) else 0) + (if j = 20 then (2141 / 500000 : ℝ) else 0) + (if j = 26 then (303 / 200000 : ℝ) else 0) + (if j = 28 then (-303 / 200000 : ℝ) else 0) + (if j = 35 then (-2141 / 500000 : ℝ) else 0) + (if j = 36 then (-9099 / 1000000 : ℝ) else 0) + (if j = 43 then (-2141 / 500000 : ℝ) else 0)) + (2 * 3 * (e z) ^ 2 * (d z) ^ 5) * ((if j = 1 then (-7 / 15625 : ℝ) else 0) + (if j = 5 then (-7 / 15625 : ℝ) else 0) + (if j = 10 then (319 / 250000 : ℝ) else 0) + (if j = 15 then (-2707 / 1000000 : ℝ) else 0) + (if j = 20 then (-319 / 250000 : ℝ) else 0) + (if j = 26 then (-7 / 15625 : ℝ) else 0) + (if j = 28 then (7 / 15625 : ℝ) else 0) + (if j = 35 then (319 / 250000 : ℝ) else 0) + (if j = 36 then (2707 / 1000000 : ℝ) else 0) + (if j = 43 then (319 / 250000 : ℝ) else 0)) + (2 * 4 * (e z) ^ 3 * (d z) ^ 4) * ((if j = 1 then (59 / 500000 : ℝ) else 0) + (if j = 5 then (59 / 500000 : ℝ) else 0) + (if j = 10 then (-341 / 1000000 : ℝ) else 0) + (if j = 15 then (361 / 500000 : ℝ) else 0) + (if j = 20 then (341 / 1000000 : ℝ) else 0) + (if j = 26 then (59 / 500000 : ℝ) else 0) + (if j = 28 then (-59 / 500000 : ℝ) else 0) + (if j = 35 then (-341 / 1000000 : ℝ) else 0) + (if j = 36 then (-361 / 500000 : ℝ) else 0) + (if j = 43 then (-341 / 1000000 : ℝ) else 0)) + (2 * 5 * (e z) ^ 4 * (d z) ^ 3) * ((if j = 1 then (-3 / 100000 : ℝ) else 0) + (if j = 5 then (-3 / 100000 : ℝ) else 0) + (if j = 10 then (87 / 1000000 : ℝ) else 0) + (if j = 15 then (-37 / 200000 : ℝ) else 0) + (if j = 20 then (-87 / 1000000 : ℝ) else 0) + (if j = 26 then (-3 / 100000 : ℝ) else 0) + (if j = 28 then (3 / 100000 : ℝ) else 0) + (if j = 35 then (87 / 1000000 : ℝ) else 0) + (if j = 36 then (37 / 200000 : ℝ) else 0) + (if j = 43 then (87 / 1000000 : ℝ) else 0)) + (2 * 6 * (e z) ^ 5 * (d z) ^ 2) * ((if j = 1 then (7 / 1000000 : ℝ) else 0) + (if j = 5 then (7 / 1000000 : ℝ) else 0) + (if j = 10 then (-11 / 500000 : ℝ) else 0) + (if j = 15 then (23 / 500000 : ℝ) else 0) + (if j = 20 then (11 / 500000 : ℝ) else 0) + (if j = 26 then (7 / 1000000 : ℝ) else 0) + (if j = 28 then (-7 / 1000000 : ℝ) else 0) + (if j = 35 then (-11 / 500000 : ℝ) else 0) + (if j = 36 then (-23 / 500000 : ℝ) else 0) + (if j = 43 then (-11 / 500000 : ℝ) else 0)) + (2 * 7 * (e z) ^ 6 * (d z) ^ 1) * ((if j = 1 then (-1 / 500000 : ℝ) else 0) + (if j = 5 then (-1 / 500000 : ℝ) else 0) + (if j = 10 then (3 / 500000 : ℝ) else 0) + (if j = 15 then (-3 / 250000 : ℝ) else 0) + (if j = 20 then (-3 / 500000 : ℝ) else 0) + (if j = 26 then (-1 / 500000 : ℝ) else 0) + (if j = 28 then (1 / 500000 : ℝ) else 0) + (if j = 35 then (3 / 500000 : ℝ) else 0) + (if j = 36 then (3 / 250000 : ℝ) else 0) + (if j = 43 then (3 / 500000 : ℝ) else 0)) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, cj_10_0, cj_10_1, cj_10_2, cj_10_3, cj_10_4, cj_10_5, cj_10_6, cj_10_7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 800000 in
theorem cq_34_0 : ∀ j : Fin 48, Cq 0 34 j = (if j = 2 then (4141 / 500000 : ℚ) else 0) + (if j = 4 then (-4141 / 500000 : ℚ) else 0) + (if j = 11 then (-4859 / 250000 : ℚ) else 0) + (if j = 12 then (-20653 / 500000 : ℚ) else 0) + (if j = 19 then (-4859 / 250000 : ℚ) else 0) + (if j = 25 then (-4141 / 500000 : ℚ) else 0) + (if j = 29 then (-4141 / 500000 : ℚ) else 0) + (if j = 34 then (4859 / 250000 : ℚ) else 0) + (if j = 39 then (-20653 / 500000 : ℚ) else 0) + (if j = 44 then (-4859 / 250000 : ℚ) else 0) := by
  decide +kernel

theorem cj_34_0 (j : Fin 48) : Cj 0 34 j = (if j = 2 then (4141 / 500000 : ℝ) else 0) + (if j = 4 then (-4141 / 500000 : ℝ) else 0) + (if j = 11 then (-4859 / 250000 : ℝ) else 0) + (if j = 12 then (-20653 / 500000 : ℝ) else 0) + (if j = 19 then (-4859 / 250000 : ℝ) else 0) + (if j = 25 then (-4141 / 500000 : ℝ) else 0) + (if j = 29 then (-4141 / 500000 : ℝ) else 0) + (if j = 34 then (4859 / 250000 : ℝ) else 0) + (if j = 39 then (-20653 / 500000 : ℝ) else 0) + (if j = 44 then (-4859 / 250000 : ℝ) else 0) := by
  rw [Cj_cast, cq_34_0]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

set_option maxHeartbeats 800000 in
theorem cq_34_1 : ∀ j : Fin 48, Cq 1 34 j = (if j = 2 then (3469 / 1000000 : ℚ) else 0) + (if j = 4 then (-3469 / 1000000 : ℚ) else 0) + (if j = 11 then (-1243 / 125000 : ℚ) else 0) + (if j = 12 then (-21171 / 1000000 : ℚ) else 0) + (if j = 19 then (-1243 / 125000 : ℚ) else 0) + (if j = 25 then (-3469 / 1000000 : ℚ) else 0) + (if j = 29 then (-3469 / 1000000 : ℚ) else 0) + (if j = 34 then (1243 / 125000 : ℚ) else 0) + (if j = 39 then (-21171 / 1000000 : ℚ) else 0) + (if j = 44 then (-1243 / 125000 : ℚ) else 0) := by
  decide +kernel

theorem cj_34_1 (j : Fin 48) : Cj 1 34 j = (if j = 2 then (3469 / 1000000 : ℝ) else 0) + (if j = 4 then (-3469 / 1000000 : ℝ) else 0) + (if j = 11 then (-1243 / 125000 : ℝ) else 0) + (if j = 12 then (-21171 / 1000000 : ℝ) else 0) + (if j = 19 then (-1243 / 125000 : ℝ) else 0) + (if j = 25 then (-3469 / 1000000 : ℝ) else 0) + (if j = 29 then (-3469 / 1000000 : ℝ) else 0) + (if j = 34 then (1243 / 125000 : ℝ) else 0) + (if j = 39 then (-21171 / 1000000 : ℝ) else 0) + (if j = 44 then (-1243 / 125000 : ℝ) else 0) := by
  rw [Cj_cast, cq_34_1]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

set_option maxHeartbeats 800000 in
theorem cq_34_2 : ∀ j : Fin 48, Cq 2 34 j = (if j = 2 then (-303 / 200000 : ℚ) else 0) + (if j = 4 then (303 / 200000 : ℚ) else 0) + (if j = 11 then (2141 / 500000 : ℚ) else 0) + (if j = 12 then (9099 / 1000000 : ℚ) else 0) + (if j = 19 then (2141 / 500000 : ℚ) else 0) + (if j = 25 then (303 / 200000 : ℚ) else 0) + (if j = 29 then (303 / 200000 : ℚ) else 0) + (if j = 34 then (-2141 / 500000 : ℚ) else 0) + (if j = 39 then (9099 / 1000000 : ℚ) else 0) + (if j = 44 then (2141 / 500000 : ℚ) else 0) := by
  decide +kernel

theorem cj_34_2 (j : Fin 48) : Cj 2 34 j = (if j = 2 then (-303 / 200000 : ℝ) else 0) + (if j = 4 then (303 / 200000 : ℝ) else 0) + (if j = 11 then (2141 / 500000 : ℝ) else 0) + (if j = 12 then (9099 / 1000000 : ℝ) else 0) + (if j = 19 then (2141 / 500000 : ℝ) else 0) + (if j = 25 then (303 / 200000 : ℝ) else 0) + (if j = 29 then (303 / 200000 : ℝ) else 0) + (if j = 34 then (-2141 / 500000 : ℝ) else 0) + (if j = 39 then (9099 / 1000000 : ℝ) else 0) + (if j = 44 then (2141 / 500000 : ℝ) else 0) := by
  rw [Cj_cast, cq_34_2]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

set_option maxHeartbeats 800000 in
theorem cq_34_3 : ∀ j : Fin 48, Cq 3 34 j = (if j = 2 then (7 / 15625 : ℚ) else 0) + (if j = 4 then (-7 / 15625 : ℚ) else 0) + (if j = 11 then (-319 / 250000 : ℚ) else 0) + (if j = 12 then (-2707 / 1000000 : ℚ) else 0) + (if j = 19 then (-319 / 250000 : ℚ) else 0) + (if j = 25 then (-7 / 15625 : ℚ) else 0) + (if j = 29 then (-7 / 15625 : ℚ) else 0) + (if j = 34 then (319 / 250000 : ℚ) else 0) + (if j = 39 then (-2707 / 1000000 : ℚ) else 0) + (if j = 44 then (-319 / 250000 : ℚ) else 0) := by
  decide +kernel

theorem cj_34_3 (j : Fin 48) : Cj 3 34 j = (if j = 2 then (7 / 15625 : ℝ) else 0) + (if j = 4 then (-7 / 15625 : ℝ) else 0) + (if j = 11 then (-319 / 250000 : ℝ) else 0) + (if j = 12 then (-2707 / 1000000 : ℝ) else 0) + (if j = 19 then (-319 / 250000 : ℝ) else 0) + (if j = 25 then (-7 / 15625 : ℝ) else 0) + (if j = 29 then (-7 / 15625 : ℝ) else 0) + (if j = 34 then (319 / 250000 : ℝ) else 0) + (if j = 39 then (-2707 / 1000000 : ℝ) else 0) + (if j = 44 then (-319 / 250000 : ℝ) else 0) := by
  rw [Cj_cast, cq_34_3]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

set_option maxHeartbeats 800000 in
theorem cq_34_4 : ∀ j : Fin 48, Cq 4 34 j = (if j = 2 then (-59 / 500000 : ℚ) else 0) + (if j = 4 then (59 / 500000 : ℚ) else 0) + (if j = 11 then (341 / 1000000 : ℚ) else 0) + (if j = 12 then (361 / 500000 : ℚ) else 0) + (if j = 19 then (341 / 1000000 : ℚ) else 0) + (if j = 25 then (59 / 500000 : ℚ) else 0) + (if j = 29 then (59 / 500000 : ℚ) else 0) + (if j = 34 then (-341 / 1000000 : ℚ) else 0) + (if j = 39 then (361 / 500000 : ℚ) else 0) + (if j = 44 then (341 / 1000000 : ℚ) else 0) := by
  decide +kernel

theorem cj_34_4 (j : Fin 48) : Cj 4 34 j = (if j = 2 then (-59 / 500000 : ℝ) else 0) + (if j = 4 then (59 / 500000 : ℝ) else 0) + (if j = 11 then (341 / 1000000 : ℝ) else 0) + (if j = 12 then (361 / 500000 : ℝ) else 0) + (if j = 19 then (341 / 1000000 : ℝ) else 0) + (if j = 25 then (59 / 500000 : ℝ) else 0) + (if j = 29 then (59 / 500000 : ℝ) else 0) + (if j = 34 then (-341 / 1000000 : ℝ) else 0) + (if j = 39 then (361 / 500000 : ℝ) else 0) + (if j = 44 then (341 / 1000000 : ℝ) else 0) := by
  rw [Cj_cast, cq_34_4]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

set_option maxHeartbeats 800000 in
theorem cq_34_5 : ∀ j : Fin 48, Cq 5 34 j = (if j = 2 then (3 / 100000 : ℚ) else 0) + (if j = 4 then (-3 / 100000 : ℚ) else 0) + (if j = 11 then (-87 / 1000000 : ℚ) else 0) + (if j = 12 then (-37 / 200000 : ℚ) else 0) + (if j = 19 then (-87 / 1000000 : ℚ) else 0) + (if j = 25 then (-3 / 100000 : ℚ) else 0) + (if j = 29 then (-3 / 100000 : ℚ) else 0) + (if j = 34 then (87 / 1000000 : ℚ) else 0) + (if j = 39 then (-37 / 200000 : ℚ) else 0) + (if j = 44 then (-87 / 1000000 : ℚ) else 0) := by
  decide +kernel

theorem cj_34_5 (j : Fin 48) : Cj 5 34 j = (if j = 2 then (3 / 100000 : ℝ) else 0) + (if j = 4 then (-3 / 100000 : ℝ) else 0) + (if j = 11 then (-87 / 1000000 : ℝ) else 0) + (if j = 12 then (-37 / 200000 : ℝ) else 0) + (if j = 19 then (-87 / 1000000 : ℝ) else 0) + (if j = 25 then (-3 / 100000 : ℝ) else 0) + (if j = 29 then (-3 / 100000 : ℝ) else 0) + (if j = 34 then (87 / 1000000 : ℝ) else 0) + (if j = 39 then (-37 / 200000 : ℝ) else 0) + (if j = 44 then (-87 / 1000000 : ℝ) else 0) := by
  rw [Cj_cast, cq_34_5]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

set_option maxHeartbeats 800000 in
theorem cq_34_6 : ∀ j : Fin 48, Cq 6 34 j = (if j = 2 then (-7 / 1000000 : ℚ) else 0) + (if j = 4 then (7 / 1000000 : ℚ) else 0) + (if j = 11 then (11 / 500000 : ℚ) else 0) + (if j = 12 then (23 / 500000 : ℚ) else 0) + (if j = 19 then (11 / 500000 : ℚ) else 0) + (if j = 25 then (7 / 1000000 : ℚ) else 0) + (if j = 29 then (7 / 1000000 : ℚ) else 0) + (if j = 34 then (-11 / 500000 : ℚ) else 0) + (if j = 39 then (23 / 500000 : ℚ) else 0) + (if j = 44 then (11 / 500000 : ℚ) else 0) := by
  decide +kernel

theorem cj_34_6 (j : Fin 48) : Cj 6 34 j = (if j = 2 then (-7 / 1000000 : ℝ) else 0) + (if j = 4 then (7 / 1000000 : ℝ) else 0) + (if j = 11 then (11 / 500000 : ℝ) else 0) + (if j = 12 then (23 / 500000 : ℝ) else 0) + (if j = 19 then (11 / 500000 : ℝ) else 0) + (if j = 25 then (7 / 1000000 : ℝ) else 0) + (if j = 29 then (7 / 1000000 : ℝ) else 0) + (if j = 34 then (-11 / 500000 : ℝ) else 0) + (if j = 39 then (23 / 500000 : ℝ) else 0) + (if j = 44 then (11 / 500000 : ℝ) else 0) := by
  rw [Cj_cast, cq_34_6]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

set_option maxHeartbeats 800000 in
theorem cq_34_7 : ∀ j : Fin 48, Cq 7 34 j = (if j = 2 then (1 / 500000 : ℚ) else 0) + (if j = 4 then (-1 / 500000 : ℚ) else 0) + (if j = 11 then (-3 / 500000 : ℚ) else 0) + (if j = 12 then (-3 / 250000 : ℚ) else 0) + (if j = 19 then (-3 / 500000 : ℚ) else 0) + (if j = 25 then (-1 / 500000 : ℚ) else 0) + (if j = 29 then (-1 / 500000 : ℚ) else 0) + (if j = 34 then (3 / 500000 : ℚ) else 0) + (if j = 39 then (-3 / 250000 : ℚ) else 0) + (if j = 44 then (-3 / 500000 : ℚ) else 0) := by
  decide +kernel

theorem cj_34_7 (j : Fin 48) : Cj 7 34 j = (if j = 2 then (1 / 500000 : ℝ) else 0) + (if j = 4 then (-1 / 500000 : ℝ) else 0) + (if j = 11 then (-3 / 500000 : ℝ) else 0) + (if j = 12 then (-3 / 250000 : ℝ) else 0) + (if j = 19 then (-3 / 500000 : ℝ) else 0) + (if j = 25 then (-1 / 500000 : ℝ) else 0) + (if j = 29 then (-1 / 500000 : ℝ) else 0) + (if j = 34 then (3 / 500000 : ℝ) else 0) + (if j = 39 then (-3 / 250000 : ℝ) else 0) + (if j = 44 then (-3 / 500000 : ℝ) else 0) := by
  rw [Cj_cast, cq_34_7]
  simp only [Rat.cast_add, cast_ite]
  push_cast
  <;> rfl

theorem a_34 (z : ℝ) (j : Fin 48) : A48 z 34 j = ((e z) ^ 0 * (d z) ^ 7) * ((if j = 2 then (4141 / 500000 : ℝ) else 0) + (if j = 4 then (-4141 / 500000 : ℝ) else 0) + (if j = 11 then (-4859 / 250000 : ℝ) else 0) + (if j = 12 then (-20653 / 500000 : ℝ) else 0) + (if j = 19 then (-4859 / 250000 : ℝ) else 0) + (if j = 25 then (-4141 / 500000 : ℝ) else 0) + (if j = 29 then (-4141 / 500000 : ℝ) else 0) + (if j = 34 then (4859 / 250000 : ℝ) else 0) + (if j = 39 then (-20653 / 500000 : ℝ) else 0) + (if j = 44 then (-4859 / 250000 : ℝ) else 0)) + ((e z) ^ 1 * (d z) ^ 6) * ((if j = 2 then (3469 / 1000000 : ℝ) else 0) + (if j = 4 then (-3469 / 1000000 : ℝ) else 0) + (if j = 11 then (-1243 / 125000 : ℝ) else 0) + (if j = 12 then (-21171 / 1000000 : ℝ) else 0) + (if j = 19 then (-1243 / 125000 : ℝ) else 0) + (if j = 25 then (-3469 / 1000000 : ℝ) else 0) + (if j = 29 then (-3469 / 1000000 : ℝ) else 0) + (if j = 34 then (1243 / 125000 : ℝ) else 0) + (if j = 39 then (-21171 / 1000000 : ℝ) else 0) + (if j = 44 then (-1243 / 125000 : ℝ) else 0)) + ((e z) ^ 2 * (d z) ^ 5) * ((if j = 2 then (-303 / 200000 : ℝ) else 0) + (if j = 4 then (303 / 200000 : ℝ) else 0) + (if j = 11 then (2141 / 500000 : ℝ) else 0) + (if j = 12 then (9099 / 1000000 : ℝ) else 0) + (if j = 19 then (2141 / 500000 : ℝ) else 0) + (if j = 25 then (303 / 200000 : ℝ) else 0) + (if j = 29 then (303 / 200000 : ℝ) else 0) + (if j = 34 then (-2141 / 500000 : ℝ) else 0) + (if j = 39 then (9099 / 1000000 : ℝ) else 0) + (if j = 44 then (2141 / 500000 : ℝ) else 0)) + ((e z) ^ 3 * (d z) ^ 4) * ((if j = 2 then (7 / 15625 : ℝ) else 0) + (if j = 4 then (-7 / 15625 : ℝ) else 0) + (if j = 11 then (-319 / 250000 : ℝ) else 0) + (if j = 12 then (-2707 / 1000000 : ℝ) else 0) + (if j = 19 then (-319 / 250000 : ℝ) else 0) + (if j = 25 then (-7 / 15625 : ℝ) else 0) + (if j = 29 then (-7 / 15625 : ℝ) else 0) + (if j = 34 then (319 / 250000 : ℝ) else 0) + (if j = 39 then (-2707 / 1000000 : ℝ) else 0) + (if j = 44 then (-319 / 250000 : ℝ) else 0)) + ((e z) ^ 4 * (d z) ^ 3) * ((if j = 2 then (-59 / 500000 : ℝ) else 0) + (if j = 4 then (59 / 500000 : ℝ) else 0) + (if j = 11 then (341 / 1000000 : ℝ) else 0) + (if j = 12 then (361 / 500000 : ℝ) else 0) + (if j = 19 then (341 / 1000000 : ℝ) else 0) + (if j = 25 then (59 / 500000 : ℝ) else 0) + (if j = 29 then (59 / 500000 : ℝ) else 0) + (if j = 34 then (-341 / 1000000 : ℝ) else 0) + (if j = 39 then (361 / 500000 : ℝ) else 0) + (if j = 44 then (341 / 1000000 : ℝ) else 0)) + ((e z) ^ 5 * (d z) ^ 2) * ((if j = 2 then (3 / 100000 : ℝ) else 0) + (if j = 4 then (-3 / 100000 : ℝ) else 0) + (if j = 11 then (-87 / 1000000 : ℝ) else 0) + (if j = 12 then (-37 / 200000 : ℝ) else 0) + (if j = 19 then (-87 / 1000000 : ℝ) else 0) + (if j = 25 then (-3 / 100000 : ℝ) else 0) + (if j = 29 then (-3 / 100000 : ℝ) else 0) + (if j = 34 then (87 / 1000000 : ℝ) else 0) + (if j = 39 then (-37 / 200000 : ℝ) else 0) + (if j = 44 then (-87 / 1000000 : ℝ) else 0)) + ((e z) ^ 6 * (d z) ^ 1) * ((if j = 2 then (-7 / 1000000 : ℝ) else 0) + (if j = 4 then (7 / 1000000 : ℝ) else 0) + (if j = 11 then (11 / 500000 : ℝ) else 0) + (if j = 12 then (23 / 500000 : ℝ) else 0) + (if j = 19 then (11 / 500000 : ℝ) else 0) + (if j = 25 then (7 / 1000000 : ℝ) else 0) + (if j = 29 then (7 / 1000000 : ℝ) else 0) + (if j = 34 then (-11 / 500000 : ℝ) else 0) + (if j = 39 then (23 / 500000 : ℝ) else 0) + (if j = 44 then (11 / 500000 : ℝ) else 0)) + ((e z) ^ 7 * (d z) ^ 0) * ((if j = 2 then (1 / 500000 : ℝ) else 0) + (if j = 4 then (-1 / 500000 : ℝ) else 0) + (if j = 11 then (-3 / 500000 : ℝ) else 0) + (if j = 12 then (-3 / 250000 : ℝ) else 0) + (if j = 19 then (-3 / 500000 : ℝ) else 0) + (if j = 25 then (-1 / 500000 : ℝ) else 0) + (if j = 29 then (-1 / 500000 : ℝ) else 0) + (if j = 34 then (3 / 500000 : ℝ) else 0) + (if j = 39 then (-3 / 250000 : ℝ) else 0) + (if j = 44 then (-3 / 500000 : ℝ) else 0)) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, cj_34_0, cj_34_1, cj_34_2, cj_34_3, cj_34_4, cj_34_5, cj_34_6, cj_34_7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

theorem bp_34 (z : ℝ) (j : Fin 48) : B48 z 34 j = (2 * 0 * (e z) ^ 0 * (d z) ^ 8) * ((if j = 2 then (4141 / 500000 : ℝ) else 0) + (if j = 4 then (-4141 / 500000 : ℝ) else 0) + (if j = 11 then (-4859 / 250000 : ℝ) else 0) + (if j = 12 then (-20653 / 500000 : ℝ) else 0) + (if j = 19 then (-4859 / 250000 : ℝ) else 0) + (if j = 25 then (-4141 / 500000 : ℝ) else 0) + (if j = 29 then (-4141 / 500000 : ℝ) else 0) + (if j = 34 then (4859 / 250000 : ℝ) else 0) + (if j = 39 then (-20653 / 500000 : ℝ) else 0) + (if j = 44 then (-4859 / 250000 : ℝ) else 0)) + (2 * 1 * (e z) ^ 0 * (d z) ^ 7) * ((if j = 2 then (3469 / 1000000 : ℝ) else 0) + (if j = 4 then (-3469 / 1000000 : ℝ) else 0) + (if j = 11 then (-1243 / 125000 : ℝ) else 0) + (if j = 12 then (-21171 / 1000000 : ℝ) else 0) + (if j = 19 then (-1243 / 125000 : ℝ) else 0) + (if j = 25 then (-3469 / 1000000 : ℝ) else 0) + (if j = 29 then (-3469 / 1000000 : ℝ) else 0) + (if j = 34 then (1243 / 125000 : ℝ) else 0) + (if j = 39 then (-21171 / 1000000 : ℝ) else 0) + (if j = 44 then (-1243 / 125000 : ℝ) else 0)) + (2 * 2 * (e z) ^ 1 * (d z) ^ 6) * ((if j = 2 then (-303 / 200000 : ℝ) else 0) + (if j = 4 then (303 / 200000 : ℝ) else 0) + (if j = 11 then (2141 / 500000 : ℝ) else 0) + (if j = 12 then (9099 / 1000000 : ℝ) else 0) + (if j = 19 then (2141 / 500000 : ℝ) else 0) + (if j = 25 then (303 / 200000 : ℝ) else 0) + (if j = 29 then (303 / 200000 : ℝ) else 0) + (if j = 34 then (-2141 / 500000 : ℝ) else 0) + (if j = 39 then (9099 / 1000000 : ℝ) else 0) + (if j = 44 then (2141 / 500000 : ℝ) else 0)) + (2 * 3 * (e z) ^ 2 * (d z) ^ 5) * ((if j = 2 then (7 / 15625 : ℝ) else 0) + (if j = 4 then (-7 / 15625 : ℝ) else 0) + (if j = 11 then (-319 / 250000 : ℝ) else 0) + (if j = 12 then (-2707 / 1000000 : ℝ) else 0) + (if j = 19 then (-319 / 250000 : ℝ) else 0) + (if j = 25 then (-7 / 15625 : ℝ) else 0) + (if j = 29 then (-7 / 15625 : ℝ) else 0) + (if j = 34 then (319 / 250000 : ℝ) else 0) + (if j = 39 then (-2707 / 1000000 : ℝ) else 0) + (if j = 44 then (-319 / 250000 : ℝ) else 0)) + (2 * 4 * (e z) ^ 3 * (d z) ^ 4) * ((if j = 2 then (-59 / 500000 : ℝ) else 0) + (if j = 4 then (59 / 500000 : ℝ) else 0) + (if j = 11 then (341 / 1000000 : ℝ) else 0) + (if j = 12 then (361 / 500000 : ℝ) else 0) + (if j = 19 then (341 / 1000000 : ℝ) else 0) + (if j = 25 then (59 / 500000 : ℝ) else 0) + (if j = 29 then (59 / 500000 : ℝ) else 0) + (if j = 34 then (-341 / 1000000 : ℝ) else 0) + (if j = 39 then (361 / 500000 : ℝ) else 0) + (if j = 44 then (341 / 1000000 : ℝ) else 0)) + (2 * 5 * (e z) ^ 4 * (d z) ^ 3) * ((if j = 2 then (3 / 100000 : ℝ) else 0) + (if j = 4 then (-3 / 100000 : ℝ) else 0) + (if j = 11 then (-87 / 1000000 : ℝ) else 0) + (if j = 12 then (-37 / 200000 : ℝ) else 0) + (if j = 19 then (-87 / 1000000 : ℝ) else 0) + (if j = 25 then (-3 / 100000 : ℝ) else 0) + (if j = 29 then (-3 / 100000 : ℝ) else 0) + (if j = 34 then (87 / 1000000 : ℝ) else 0) + (if j = 39 then (-37 / 200000 : ℝ) else 0) + (if j = 44 then (-87 / 1000000 : ℝ) else 0)) + (2 * 6 * (e z) ^ 5 * (d z) ^ 2) * ((if j = 2 then (-7 / 1000000 : ℝ) else 0) + (if j = 4 then (7 / 1000000 : ℝ) else 0) + (if j = 11 then (11 / 500000 : ℝ) else 0) + (if j = 12 then (23 / 500000 : ℝ) else 0) + (if j = 19 then (11 / 500000 : ℝ) else 0) + (if j = 25 then (7 / 1000000 : ℝ) else 0) + (if j = 29 then (7 / 1000000 : ℝ) else 0) + (if j = 34 then (-11 / 500000 : ℝ) else 0) + (if j = 39 then (23 / 500000 : ℝ) else 0) + (if j = 44 then (11 / 500000 : ℝ) else 0)) + (2 * 7 * (e z) ^ 6 * (d z) ^ 1) * ((if j = 2 then (1 / 500000 : ℝ) else 0) + (if j = 4 then (-1 / 500000 : ℝ) else 0) + (if j = 11 then (-3 / 500000 : ℝ) else 0) + (if j = 12 then (-3 / 250000 : ℝ) else 0) + (if j = 19 then (-3 / 500000 : ℝ) else 0) + (if j = 25 then (-1 / 500000 : ℝ) else 0) + (if j = 29 then (-1 / 500000 : ℝ) else 0) + (if j = 34 then (3 / 500000 : ℝ) else 0) + (if j = 39 then (-3 / 250000 : ℝ) else 0) + (if j = 44 then (-3 / 500000 : ℝ) else 0)) := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_eight, cj_34_0, cj_34_1, cj_34_2, cj_34_3, cj_34_4, cj_34_5, cj_34_6, cj_34_7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

end CPhysUnit557Dense10Polynomial656

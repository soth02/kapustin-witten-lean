import CAngularOperatorInterface

/-!
# Finite symmetry facts for the frozen Clifford tables (packet 017, helper A)

Skew-symmetry, Clifford anticommutation and the radial cancellation of the seed connection, all
proved on the literal integer tables of `CAngularOperatorInterface` by finite case analysis.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWAngularFinite

open KWAngularOperator KWStaticKWAlgebra KWPhysPolar
open scoped RealInnerProductSpace InnerProductSpace

/-! ## A1. Skew-symmetry -/

theorem K_skew (j : Fin 3) (a b : Fin 8) : K j a b = -(K j b a) := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num

theorem N_skew (i : Fin 4) (a b : Fin 8) : N i a b = -(N i b a) := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num

/-! ## A2. Clifford anticommutation of the `K` tables (per-pair helpers) -/
theorem KK_00 (a b : Fin 8) :
    (∑ l, K 0 a l * K 0 l b) + ∑ l, K 0 a l * K 0 l b =
      if (0 : Fin 3) = 0 then (if a = b then -2 else 0) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KK_01 (a b : Fin 8) :
    (∑ l, K 0 a l * K 1 l b) + ∑ l, K 1 a l * K 0 l b =
      if (0 : Fin 3) = 1 then (if a = b then -2 else 0) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KK_02 (a b : Fin 8) :
    (∑ l, K 0 a l * K 2 l b) + ∑ l, K 2 a l * K 0 l b =
      if (0 : Fin 3) = 2 then (if a = b then -2 else 0) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KK_10 (a b : Fin 8) :
    (∑ l, K 1 a l * K 0 l b) + ∑ l, K 0 a l * K 1 l b =
      if (1 : Fin 3) = 0 then (if a = b then -2 else 0) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KK_11 (a b : Fin 8) :
    (∑ l, K 1 a l * K 1 l b) + ∑ l, K 1 a l * K 1 l b =
      if (1 : Fin 3) = 1 then (if a = b then -2 else 0) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KK_12 (a b : Fin 8) :
    (∑ l, K 1 a l * K 2 l b) + ∑ l, K 2 a l * K 1 l b =
      if (1 : Fin 3) = 2 then (if a = b then -2 else 0) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KK_20 (a b : Fin 8) :
    (∑ l, K 2 a l * K 0 l b) + ∑ l, K 0 a l * K 2 l b =
      if (2 : Fin 3) = 0 then (if a = b then -2 else 0) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KK_21 (a b : Fin 8) :
    (∑ l, K 2 a l * K 1 l b) + ∑ l, K 1 a l * K 2 l b =
      if (2 : Fin 3) = 1 then (if a = b then -2 else 0) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KK_22 (a b : Fin 8) :
    (∑ l, K 2 a l * K 2 l b) + ∑ l, K 2 a l * K 2 l b =
      if (2 : Fin 3) = 2 then (if a = b then -2 else 0) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem K_anticomm (k j : Fin 3) (a b : Fin 8) :
    (∑ l, K k a l * K j l b) + ∑ l, K j a l * K k l b =
      if k = j then (if a = b then -2 else 0) else 0 := by
  fin_cases k <;> fin_cases j
  exacts [KK_00 a b, KK_01 a b, KK_02 a b, KK_10 a b, KK_11 a b, KK_12 a b,
    KK_20 a b, KK_21 a b, KK_22 a b]

/-! ## A3. `K`–`N` anticommutation (per-pair helpers) -/
theorem KN_00 (a b : Fin 8) :
    (∑ l, K 0 a l * N 0 l b) + ∑ l, N 0 a l * K 0 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KN_01 (a b : Fin 8) :
    (∑ l, K 0 a l * N 1 l b) + ∑ l, N 1 a l * K 0 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KN_02 (a b : Fin 8) :
    (∑ l, K 0 a l * N 2 l b) + ∑ l, N 2 a l * K 0 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KN_03 (a b : Fin 8) :
    (∑ l, K 0 a l * N 3 l b) + ∑ l, N 3 a l * K 0 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KN_10 (a b : Fin 8) :
    (∑ l, K 1 a l * N 0 l b) + ∑ l, N 0 a l * K 1 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KN_11 (a b : Fin 8) :
    (∑ l, K 1 a l * N 1 l b) + ∑ l, N 1 a l * K 1 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KN_12 (a b : Fin 8) :
    (∑ l, K 1 a l * N 2 l b) + ∑ l, N 2 a l * K 1 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KN_13 (a b : Fin 8) :
    (∑ l, K 1 a l * N 3 l b) + ∑ l, N 3 a l * K 1 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KN_20 (a b : Fin 8) :
    (∑ l, K 2 a l * N 0 l b) + ∑ l, N 0 a l * K 2 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KN_21 (a b : Fin 8) :
    (∑ l, K 2 a l * N 1 l b) + ∑ l, N 1 a l * K 2 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KN_22 (a b : Fin 8) :
    (∑ l, K 2 a l * N 2 l b) + ∑ l, N 2 a l * K 2 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KN_23 (a b : Fin 8) :
    (∑ l, K 2 a l * N 3 l b) + ∑ l, N 3 a l * K 2 l b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K, N, K1, K2, K3, N0, N1, N2, N3, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> norm_num
theorem KN_anticomm (k : Fin 3) (i : Fin 4) (a b : Fin 8) :
    (∑ l, K k a l * N i l b) + ∑ l, N i a l * K k l b = 0 := by
  fin_cases k <;> fin_cases i
  exacts [KN_00 a b, KN_01 a b, KN_02 a b, KN_03 a b, KN_10 a b, KN_11 a b, KN_12 a b, KN_13 a b,
    KN_20 a b, KN_21 a b, KN_22 a b, KN_23 a b]

/-! ## A4. Radial cancellation of the seed connection: `∑ⱼ nⱼ • A_{j+1}(n) = 0` -/

theorem seedA_radial_cancel (n : E3) :
    (∑ j : Fin 3, n j • seedA n (spatialConnectionIndex j)) = 0 := by
  funext k
  fin_cases k <;>
    simp [seedA, spatialConnectionIndex, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.cons_val_succ, Matrix.tail_cons] <;>
    ring

end KWAngularFinite

end

#print axioms KWAngularFinite.K_skew
#print axioms KWAngularFinite.N_skew
#print axioms KWAngularFinite.K_anticomm
#print axioms KWAngularFinite.KN_anticomm
#print axioms KWAngularFinite.seedA_radial_cancel

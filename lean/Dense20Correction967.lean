import Dense20Data967
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense20967
open CPhysUnit557Rows20_21Clearing272

theorem correction_symmetric (l : Fin 8) : (Cj l).transpose = Cj l := by
  exact CPhysUnit557ConcreteCorrection239.literal_concrete_correction_coefficients_symmetric l
theorem A_symmetric (z : ℝ) : (A48 z).transpose = A48 z := by
  simp only [A48, Matrix.transpose_sum, Matrix.transpose_smul, correction_symmetric]
theorem A_swap (z : ℝ) (i j : Fin 48) : A48 z i j = A48 z j i := by
  exact congrFun (congrFun (A_symmetric z) j) i
theorem lambda_swap (i j : Fin 48) : Λ i j = Λ j i := by
  exact congrFun (congrFun CPhysUnitLambda145.Lambda_symmetric j) i

noncomputable def cc (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (i j : Fin 48) : ℝ :=
  ∑ g : Fin 8, if i.val ∈ idx g ∧ j.val ∈ idx g then
    ((((((R g).getD l.val []).getD ((idx g).idxOf i.val) []).getD ((idx g).idxOf j.val) 0):ℚ):ℝ)
  else 0
noncomputable def sc (w : Fin 8 → ℝ) (R : Fin 8 → List (List (List ℚ))) (g : Fin 8) (r c : ℕ) : ℝ :=
  ∑ l : Fin 8, w l * (((((R g).getD l.val []).getD r []).getD c 0 : ℚ) : ℝ)
theorem cv8_0 : (0:Fin 8).val = 0 := rfl
theorem cv8_1 : (1:Fin 8).val = 1 := rfl
theorem cv8_2 : (2:Fin 8).val = 2 := rfl
theorem cv8_3 : (3:Fin 8).val = 3 := rfl
theorem cv8_4 : (4:Fin 8).val = 4 := rfl
theorem cv8_5 : (5:Fin 8).val = 5 := rfl
theorem cv8_6 : (6:Fin 8).val = 6 := rfl
theorem cv8_7 : (7:Fin 8).val = 7 := rfl
theorem cv10_0 : (0:Fin 10).val = 0 := rfl
theorem cv10_1 : (1:Fin 10).val = 1 := rfl
theorem cv10_2 : (2:Fin 10).val = 2 := rfl
theorem cv10_3 : (3:Fin 10).val = 3 := rfl
theorem cv10_4 : (4:Fin 10).val = 4 := rfl
theorem cv10_5 : (5:Fin 10).val = 5 := rfl
theorem cv10_6 : (6:Fin 10).val = 6 := rfl
theorem cv10_7 : (7:Fin 10).val = 7 := rfl
theorem cv10_8 : (8:Fin 10).val = 8 := rfl
theorem cv10_9 : (9:Fin 10).val = 9 := rfl
theorem cv48_0 : (0:Fin 48).val = 0 := rfl
theorem cv48_1 : (1:Fin 48).val = 1 := rfl
theorem cv48_2 : (2:Fin 48).val = 2 := rfl
theorem cv48_3 : (3:Fin 48).val = 3 := rfl
theorem cv48_4 : (4:Fin 48).val = 4 := rfl
theorem cv48_5 : (5:Fin 48).val = 5 := rfl
theorem cv48_6 : (6:Fin 48).val = 6 := rfl
theorem cv48_7 : (7:Fin 48).val = 7 := rfl
theorem cv48_8 : (8:Fin 48).val = 8 := rfl
theorem cv48_9 : (9:Fin 48).val = 9 := rfl
theorem cv48_10 : (10:Fin 48).val = 10 := rfl
theorem cv48_11 : (11:Fin 48).val = 11 := rfl
theorem cv48_12 : (12:Fin 48).val = 12 := rfl
theorem cv48_13 : (13:Fin 48).val = 13 := rfl
theorem cv48_14 : (14:Fin 48).val = 14 := rfl
theorem cv48_15 : (15:Fin 48).val = 15 := rfl
theorem cv48_16 : (16:Fin 48).val = 16 := rfl
theorem cv48_17 : (17:Fin 48).val = 17 := rfl
theorem cv48_18 : (18:Fin 48).val = 18 := rfl
theorem cv48_19 : (19:Fin 48).val = 19 := rfl
theorem cv48_20 : (20:Fin 48).val = 20 := rfl
theorem cv48_21 : (21:Fin 48).val = 21 := rfl
theorem cv48_22 : (22:Fin 48).val = 22 := rfl
theorem cv48_23 : (23:Fin 48).val = 23 := rfl
theorem cv48_24 : (24:Fin 48).val = 24 := rfl
theorem cv48_25 : (25:Fin 48).val = 25 := rfl
theorem cv48_26 : (26:Fin 48).val = 26 := rfl
theorem cv48_27 : (27:Fin 48).val = 27 := rfl
theorem cv48_28 : (28:Fin 48).val = 28 := rfl
theorem cv48_29 : (29:Fin 48).val = 29 := rfl
theorem cv48_30 : (30:Fin 48).val = 30 := rfl
theorem cv48_31 : (31:Fin 48).val = 31 := rfl
theorem cv48_32 : (32:Fin 48).val = 32 := rfl
theorem cv48_33 : (33:Fin 48).val = 33 := rfl
theorem cv48_34 : (34:Fin 48).val = 34 := rfl
theorem cv48_35 : (35:Fin 48).val = 35 := rfl
theorem cv48_36 : (36:Fin 48).val = 36 := rfl
theorem cv48_37 : (37:Fin 48).val = 37 := rfl
theorem cv48_38 : (38:Fin 48).val = 38 := rfl
theorem cv48_39 : (39:Fin 48).val = 39 := rfl
theorem cv48_40 : (40:Fin 48).val = 40 := rfl
theorem cv48_41 : (41:Fin 48).val = 41 := rfl
theorem cv48_42 : (42:Fin 48).val = 42 := rfl
theorem cv48_43 : (43:Fin 48).val = 43 := rfl
theorem cv48_44 : (44:Fin 48).val = 44 := rfl
theorem cv48_45 : (45:Fin 48).val = 45 := rfl
theorem cv48_46 : (46:Fin 48).val = 46 := rfl
theorem cv48_47 : (47:Fin 48).val = 47 := rfl

noncomputable def emb1 (r : Fin 10) : Fin 48 := ![1,5,10,15,20,26,28,35,36,43] r

noncomputable def aa1 (z : ℝ) (r c : Fin 10) : ℝ := sc (fun l => e z ^ l.val * d z ^ (7-l.val)) raw 1 r.val c.val

noncomputable def bb1 (z : ℝ) (r c : Fin 10) : ℝ := sc (fun l => 2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) raw 1 r.val c.val

set_option maxHeartbeats 800000 in
theorem cc_embed1_0 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb1 0) (emb1 c) =
    (((((R 1).getD l.val []).getD 0 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb1, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed1_1 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb1 1) (emb1 c) =
    (((((R 1).getD l.val []).getD 1 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb1, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed1_2 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb1 2) (emb1 c) =
    (((((R 1).getD l.val []).getD 2 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb1, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed1_3 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb1 3) (emb1 c) =
    (((((R 1).getD l.val []).getD 3 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb1, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed1_4 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb1 4) (emb1 c) =
    (((((R 1).getD l.val []).getD 4 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb1, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed1_5 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb1 5) (emb1 c) =
    (((((R 1).getD l.val []).getD 5 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb1, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed1_6 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb1 6) (emb1 c) =
    (((((R 1).getD l.val []).getD 6 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb1, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed1_7 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb1 7) (emb1 c) =
    (((((R 1).getD l.val []).getD 7 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb1, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed1_8 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb1 8) (emb1 c) =
    (((((R 1).getD l.val []).getD 8 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb1, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed1_9 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb1 9) (emb1 c) =
    (((((R 1).getD l.val []).getD 9 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb1, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem cc_embed1 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (r c : Fin 10) :
  cc R l (emb1 r) (emb1 c) =
    (((((R 1).getD l.val []).getD r.val []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases r
  · exact cc_embed1_0 R l c
  · exact cc_embed1_1 R l c
  · exact cc_embed1_2 R l c
  · exact cc_embed1_3 R l c
  · exact cc_embed1_4 R l c
  · exact cc_embed1_5 R l c
  · exact cc_embed1_6 R l c
  · exact cc_embed1_7 R l c
  · exact cc_embed1_8 R l c
  · exact cc_embed1_9 R l c


theorem A_embed1 (z : ℝ) (r c : Fin 10) :
  A48 z (emb1 r) (emb1 c) = aa1 z r c := by
  simp only [A48, aa1, sc, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [show Cj l (emb1 r) (emb1 c) = _ from cc_embed1 raw l r c]

theorem B_embed1 (z : ℝ) (r c : Fin 10) :
  B48 z (emb1 r) (emb1 c) = bb1 z r c := by
  simp only [B48, bb1, sc, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [show Cj l (emb1 r) (emb1 c) = _ from cc_embed1 raw l r c]

set_option maxHeartbeats 800000 in
theorem cc_row20 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
  cc R l 20 j = (if j = 1 then (((((R 1).getD l.val []).getD 4 []).getD 0 0 : ℚ) : ℝ) else 0) + (if j = 5 then (((((R 1).getD l.val []).getD 4 []).getD 1 0 : ℚ) : ℝ) else 0) + (if j = 10 then (((((R 1).getD l.val []).getD 4 []).getD 2 0 : ℚ) : ℝ) else 0) + (if j = 15 then (((((R 1).getD l.val []).getD 4 []).getD 3 0 : ℚ) : ℝ) else 0) + (if j = 20 then (((((R 1).getD l.val []).getD 4 []).getD 4 0 : ℚ) : ℝ) else 0) + (if j = 26 then (((((R 1).getD l.val []).getD 4 []).getD 5 0 : ℚ) : ℝ) else 0) + (if j = 28 then (((((R 1).getD l.val []).getD 4 []).getD 6 0 : ℚ) : ℝ) else 0) + (if j = 35 then (((((R 1).getD l.val []).getD 4 []).getD 7 0 : ℚ) : ℝ) else 0) + (if j = 36 then (((((R 1).getD l.val []).getD 4 []).getD 8 0 : ℚ) : ℝ) else 0) + (if j = 43 then (((((R 1).getD l.val []).getD 4 []).getD 9 0 : ℚ) : ℝ) else 0) := by
  fin_cases j <;> simp (config := { decide := true }) [cc, idx, Fin.sum_univ_eight, Fin.ext_iff, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem sum_row20 (w : Fin 8 → ℝ) (R : Fin 8 → List (List (List ℚ))) (j : Fin 48) :
  (∑ l : Fin 8, w l * cc R l 20 j) = (if j = 1 then sc w R 1 4 0 else 0) + (if j = 5 then sc w R 1 4 1 else 0) + (if j = 10 then sc w R 1 4 2 else 0) + (if j = 15 then sc w R 1 4 3 else 0) + (if j = 20 then sc w R 1 4 4 else 0) + (if j = 26 then sc w R 1 4 5 else 0) + (if j = 28 then sc w R 1 4 6 else 0) + (if j = 35 then sc w R 1 4 7 else 0) + (if j = 36 then sc w R 1 4 8 else 0) + (if j = 43 then sc w R 1 4 9 else 0) := by
  simp only [cc_row20]
  fin_cases j <;> simp (config := { decide := true }) [sc, Fin.sum_univ_eight, Fin.ext_iff, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem A_row20 (z : ℝ) (j : Fin 48) : A48 z 20 j = (if j = 1 then aa1 z 4 0 else 0) + (if j = 5 then aa1 z 4 1 else 0) + (if j = 10 then aa1 z 4 2 else 0) + (if j = 15 then aa1 z 4 3 else 0) + (if j = 20 then aa1 z 4 4 else 0) + (if j = 26 then aa1 z 4 5 else 0) + (if j = 28 then aa1 z 4 6 else 0) + (if j = 35 then aa1 z 4 7 else 0) + (if j = 36 then aa1 z 4 8 else 0) + (if j = 43 then aa1 z 4 9 else 0) := by
  exact sum_row20 (fun l => e z ^ l.val * d z ^ (7-l.val)) raw j

theorem ap1_0_0 (z : ℝ) : A48 z 1 1 = aa1 z 0 0 := A_embed1 z 0 0

theorem ap1_0_1 (z : ℝ) : A48 z 1 5 = aa1 z 0 1 := A_embed1 z 0 1

theorem ap1_0_2 (z : ℝ) : A48 z 1 10 = aa1 z 0 2 := A_embed1 z 0 2

theorem ap1_0_3 (z : ℝ) : A48 z 1 15 = aa1 z 0 3 := A_embed1 z 0 3

theorem ap1_0_4 (z : ℝ) : A48 z 1 20 = aa1 z 0 4 := A_embed1 z 0 4

theorem ap1_0_5 (z : ℝ) : A48 z 1 26 = aa1 z 0 5 := A_embed1 z 0 5

theorem ap1_0_6 (z : ℝ) : A48 z 1 28 = aa1 z 0 6 := A_embed1 z 0 6

theorem ap1_0_7 (z : ℝ) : A48 z 1 35 = aa1 z 0 7 := A_embed1 z 0 7

theorem ap1_0_8 (z : ℝ) : A48 z 1 36 = aa1 z 0 8 := A_embed1 z 0 8

theorem ap1_0_9 (z : ℝ) : A48 z 1 43 = aa1 z 0 9 := A_embed1 z 0 9

theorem ap1_1_0 (z : ℝ) : A48 z 5 1 = aa1 z 1 0 := A_embed1 z 1 0

theorem ap1_1_1 (z : ℝ) : A48 z 5 5 = aa1 z 1 1 := A_embed1 z 1 1

theorem ap1_1_2 (z : ℝ) : A48 z 5 10 = aa1 z 1 2 := A_embed1 z 1 2

theorem ap1_1_3 (z : ℝ) : A48 z 5 15 = aa1 z 1 3 := A_embed1 z 1 3

theorem ap1_1_4 (z : ℝ) : A48 z 5 20 = aa1 z 1 4 := A_embed1 z 1 4

theorem ap1_1_5 (z : ℝ) : A48 z 5 26 = aa1 z 1 5 := A_embed1 z 1 5

theorem ap1_1_6 (z : ℝ) : A48 z 5 28 = aa1 z 1 6 := A_embed1 z 1 6

theorem ap1_1_7 (z : ℝ) : A48 z 5 35 = aa1 z 1 7 := A_embed1 z 1 7

theorem ap1_1_8 (z : ℝ) : A48 z 5 36 = aa1 z 1 8 := A_embed1 z 1 8

theorem ap1_1_9 (z : ℝ) : A48 z 5 43 = aa1 z 1 9 := A_embed1 z 1 9

theorem ap1_2_0 (z : ℝ) : A48 z 10 1 = aa1 z 2 0 := A_embed1 z 2 0

theorem ap1_2_1 (z : ℝ) : A48 z 10 5 = aa1 z 2 1 := A_embed1 z 2 1

theorem ap1_2_2 (z : ℝ) : A48 z 10 10 = aa1 z 2 2 := A_embed1 z 2 2

theorem ap1_2_3 (z : ℝ) : A48 z 10 15 = aa1 z 2 3 := A_embed1 z 2 3

theorem ap1_2_4 (z : ℝ) : A48 z 10 20 = aa1 z 2 4 := A_embed1 z 2 4

theorem ap1_2_5 (z : ℝ) : A48 z 10 26 = aa1 z 2 5 := A_embed1 z 2 5

theorem ap1_2_6 (z : ℝ) : A48 z 10 28 = aa1 z 2 6 := A_embed1 z 2 6

theorem ap1_2_7 (z : ℝ) : A48 z 10 35 = aa1 z 2 7 := A_embed1 z 2 7

theorem ap1_2_8 (z : ℝ) : A48 z 10 36 = aa1 z 2 8 := A_embed1 z 2 8

theorem ap1_2_9 (z : ℝ) : A48 z 10 43 = aa1 z 2 9 := A_embed1 z 2 9

theorem ap1_3_0 (z : ℝ) : A48 z 15 1 = aa1 z 3 0 := A_embed1 z 3 0

theorem ap1_3_1 (z : ℝ) : A48 z 15 5 = aa1 z 3 1 := A_embed1 z 3 1

theorem ap1_3_2 (z : ℝ) : A48 z 15 10 = aa1 z 3 2 := A_embed1 z 3 2

theorem ap1_3_3 (z : ℝ) : A48 z 15 15 = aa1 z 3 3 := A_embed1 z 3 3

theorem ap1_3_4 (z : ℝ) : A48 z 15 20 = aa1 z 3 4 := A_embed1 z 3 4

theorem ap1_3_5 (z : ℝ) : A48 z 15 26 = aa1 z 3 5 := A_embed1 z 3 5

theorem ap1_3_6 (z : ℝ) : A48 z 15 28 = aa1 z 3 6 := A_embed1 z 3 6

theorem ap1_3_7 (z : ℝ) : A48 z 15 35 = aa1 z 3 7 := A_embed1 z 3 7

theorem ap1_3_8 (z : ℝ) : A48 z 15 36 = aa1 z 3 8 := A_embed1 z 3 8

theorem ap1_3_9 (z : ℝ) : A48 z 15 43 = aa1 z 3 9 := A_embed1 z 3 9

theorem ap1_4_0 (z : ℝ) : A48 z 20 1 = aa1 z 4 0 := A_embed1 z 4 0

theorem ap1_4_1 (z : ℝ) : A48 z 20 5 = aa1 z 4 1 := A_embed1 z 4 1

theorem ap1_4_2 (z : ℝ) : A48 z 20 10 = aa1 z 4 2 := A_embed1 z 4 2

theorem ap1_4_3 (z : ℝ) : A48 z 20 15 = aa1 z 4 3 := A_embed1 z 4 3

theorem ap1_4_4 (z : ℝ) : A48 z 20 20 = aa1 z 4 4 := A_embed1 z 4 4

theorem ap1_4_5 (z : ℝ) : A48 z 20 26 = aa1 z 4 5 := A_embed1 z 4 5

theorem ap1_4_6 (z : ℝ) : A48 z 20 28 = aa1 z 4 6 := A_embed1 z 4 6

theorem ap1_4_7 (z : ℝ) : A48 z 20 35 = aa1 z 4 7 := A_embed1 z 4 7

theorem ap1_4_8 (z : ℝ) : A48 z 20 36 = aa1 z 4 8 := A_embed1 z 4 8

theorem ap1_4_9 (z : ℝ) : A48 z 20 43 = aa1 z 4 9 := A_embed1 z 4 9

theorem ap1_5_0 (z : ℝ) : A48 z 26 1 = aa1 z 5 0 := A_embed1 z 5 0

theorem ap1_5_1 (z : ℝ) : A48 z 26 5 = aa1 z 5 1 := A_embed1 z 5 1

theorem ap1_5_2 (z : ℝ) : A48 z 26 10 = aa1 z 5 2 := A_embed1 z 5 2

theorem ap1_5_3 (z : ℝ) : A48 z 26 15 = aa1 z 5 3 := A_embed1 z 5 3

theorem ap1_5_4 (z : ℝ) : A48 z 26 20 = aa1 z 5 4 := A_embed1 z 5 4

theorem ap1_5_5 (z : ℝ) : A48 z 26 26 = aa1 z 5 5 := A_embed1 z 5 5

theorem ap1_5_6 (z : ℝ) : A48 z 26 28 = aa1 z 5 6 := A_embed1 z 5 6

theorem ap1_5_7 (z : ℝ) : A48 z 26 35 = aa1 z 5 7 := A_embed1 z 5 7

theorem ap1_5_8 (z : ℝ) : A48 z 26 36 = aa1 z 5 8 := A_embed1 z 5 8

theorem ap1_5_9 (z : ℝ) : A48 z 26 43 = aa1 z 5 9 := A_embed1 z 5 9

theorem ap1_6_0 (z : ℝ) : A48 z 28 1 = aa1 z 6 0 := A_embed1 z 6 0

theorem ap1_6_1 (z : ℝ) : A48 z 28 5 = aa1 z 6 1 := A_embed1 z 6 1

theorem ap1_6_2 (z : ℝ) : A48 z 28 10 = aa1 z 6 2 := A_embed1 z 6 2

theorem ap1_6_3 (z : ℝ) : A48 z 28 15 = aa1 z 6 3 := A_embed1 z 6 3

theorem ap1_6_4 (z : ℝ) : A48 z 28 20 = aa1 z 6 4 := A_embed1 z 6 4

theorem ap1_6_5 (z : ℝ) : A48 z 28 26 = aa1 z 6 5 := A_embed1 z 6 5

theorem ap1_6_6 (z : ℝ) : A48 z 28 28 = aa1 z 6 6 := A_embed1 z 6 6

theorem ap1_6_7 (z : ℝ) : A48 z 28 35 = aa1 z 6 7 := A_embed1 z 6 7

theorem ap1_6_8 (z : ℝ) : A48 z 28 36 = aa1 z 6 8 := A_embed1 z 6 8

theorem ap1_6_9 (z : ℝ) : A48 z 28 43 = aa1 z 6 9 := A_embed1 z 6 9

theorem ap1_7_0 (z : ℝ) : A48 z 35 1 = aa1 z 7 0 := A_embed1 z 7 0

theorem ap1_7_1 (z : ℝ) : A48 z 35 5 = aa1 z 7 1 := A_embed1 z 7 1

theorem ap1_7_2 (z : ℝ) : A48 z 35 10 = aa1 z 7 2 := A_embed1 z 7 2

theorem ap1_7_3 (z : ℝ) : A48 z 35 15 = aa1 z 7 3 := A_embed1 z 7 3

theorem ap1_7_4 (z : ℝ) : A48 z 35 20 = aa1 z 7 4 := A_embed1 z 7 4

theorem ap1_7_5 (z : ℝ) : A48 z 35 26 = aa1 z 7 5 := A_embed1 z 7 5

theorem ap1_7_6 (z : ℝ) : A48 z 35 28 = aa1 z 7 6 := A_embed1 z 7 6

theorem ap1_7_7 (z : ℝ) : A48 z 35 35 = aa1 z 7 7 := A_embed1 z 7 7

theorem ap1_7_8 (z : ℝ) : A48 z 35 36 = aa1 z 7 8 := A_embed1 z 7 8

theorem ap1_7_9 (z : ℝ) : A48 z 35 43 = aa1 z 7 9 := A_embed1 z 7 9

theorem ap1_8_0 (z : ℝ) : A48 z 36 1 = aa1 z 8 0 := A_embed1 z 8 0

theorem ap1_8_1 (z : ℝ) : A48 z 36 5 = aa1 z 8 1 := A_embed1 z 8 1

theorem ap1_8_2 (z : ℝ) : A48 z 36 10 = aa1 z 8 2 := A_embed1 z 8 2

theorem ap1_8_3 (z : ℝ) : A48 z 36 15 = aa1 z 8 3 := A_embed1 z 8 3

theorem ap1_8_4 (z : ℝ) : A48 z 36 20 = aa1 z 8 4 := A_embed1 z 8 4

theorem ap1_8_5 (z : ℝ) : A48 z 36 26 = aa1 z 8 5 := A_embed1 z 8 5

theorem ap1_8_6 (z : ℝ) : A48 z 36 28 = aa1 z 8 6 := A_embed1 z 8 6

theorem ap1_8_7 (z : ℝ) : A48 z 36 35 = aa1 z 8 7 := A_embed1 z 8 7

theorem ap1_8_8 (z : ℝ) : A48 z 36 36 = aa1 z 8 8 := A_embed1 z 8 8

theorem ap1_8_9 (z : ℝ) : A48 z 36 43 = aa1 z 8 9 := A_embed1 z 8 9

theorem ap1_9_0 (z : ℝ) : A48 z 43 1 = aa1 z 9 0 := A_embed1 z 9 0

theorem ap1_9_1 (z : ℝ) : A48 z 43 5 = aa1 z 9 1 := A_embed1 z 9 1

theorem ap1_9_2 (z : ℝ) : A48 z 43 10 = aa1 z 9 2 := A_embed1 z 9 2

theorem ap1_9_3 (z : ℝ) : A48 z 43 15 = aa1 z 9 3 := A_embed1 z 9 3

theorem ap1_9_4 (z : ℝ) : A48 z 43 20 = aa1 z 9 4 := A_embed1 z 9 4

theorem ap1_9_5 (z : ℝ) : A48 z 43 26 = aa1 z 9 5 := A_embed1 z 9 5

theorem ap1_9_6 (z : ℝ) : A48 z 43 28 = aa1 z 9 6 := A_embed1 z 9 6

theorem ap1_9_7 (z : ℝ) : A48 z 43 35 = aa1 z 9 7 := A_embed1 z 9 7

theorem ap1_9_8 (z : ℝ) : A48 z 43 36 = aa1 z 9 8 := A_embed1 z 9 8

theorem ap1_9_9 (z : ℝ) : A48 z 43 43 = aa1 z 9 9 := A_embed1 z 9 9

theorem bp1_0 (z : ℝ) : B48 z 20 1 = bb1 z 4 0 := B_embed1 z 4 0

theorem bp1_1 (z : ℝ) : B48 z 20 5 = bb1 z 4 1 := B_embed1 z 4 1

theorem bp1_2 (z : ℝ) : B48 z 20 10 = bb1 z 4 2 := B_embed1 z 4 2

theorem bp1_3 (z : ℝ) : B48 z 20 15 = bb1 z 4 3 := B_embed1 z 4 3

theorem bp1_4 (z : ℝ) : B48 z 20 20 = bb1 z 4 4 := B_embed1 z 4 4

theorem bp1_5 (z : ℝ) : B48 z 20 26 = bb1 z 4 5 := B_embed1 z 4 5

theorem bp1_6 (z : ℝ) : B48 z 20 28 = bb1 z 4 6 := B_embed1 z 4 6

theorem bp1_7 (z : ℝ) : B48 z 20 35 = bb1 z 4 7 := B_embed1 z 4 7

theorem bp1_8 (z : ℝ) : B48 z 20 36 = bb1 z 4 8 := B_embed1 z 4 8

theorem bp1_9 (z : ℝ) : B48 z 20 43 = bb1 z 4 9 := B_embed1 z 4 9

noncomputable def emb2 (r : Fin 10) : Fin 48 := ![2,4,11,12,19,25,29,34,39,44] r

noncomputable def aa2 (z : ℝ) (r c : Fin 10) : ℝ := sc (fun l => e z ^ l.val * d z ^ (7-l.val)) raw 2 r.val c.val

noncomputable def bb2 (z : ℝ) (r c : Fin 10) : ℝ := sc (fun l => 2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) raw 2 r.val c.val

set_option maxHeartbeats 800000 in
theorem cc_embed2_0 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb2 0) (emb2 c) =
    (((((R 2).getD l.val []).getD 0 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb2, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed2_1 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb2 1) (emb2 c) =
    (((((R 2).getD l.val []).getD 1 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb2, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed2_2 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb2 2) (emb2 c) =
    (((((R 2).getD l.val []).getD 2 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb2, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed2_3 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb2 3) (emb2 c) =
    (((((R 2).getD l.val []).getD 3 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb2, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed2_4 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb2 4) (emb2 c) =
    (((((R 2).getD l.val []).getD 4 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb2, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed2_5 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb2 5) (emb2 c) =
    (((((R 2).getD l.val []).getD 5 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb2, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed2_6 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb2 6) (emb2 c) =
    (((((R 2).getD l.val []).getD 6 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb2, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed2_7 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb2 7) (emb2 c) =
    (((((R 2).getD l.val []).getD 7 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb2, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed2_8 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb2 8) (emb2 c) =
    (((((R 2).getD l.val []).getD 8 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb2, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem cc_embed2_9 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (c : Fin 10) :
  cc R l (emb2 9) (emb2 c) =
    (((((R 2).getD l.val []).getD 9 []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases c <;> simp (config := { decide := true }) [cc, idx, emb2, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem cc_embed2 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (r c : Fin 10) :
  cc R l (emb2 r) (emb2 c) =
    (((((R 2).getD l.val []).getD r.val []).getD c.val 0 : ℚ) : ℝ) := by
  fin_cases r
  · exact cc_embed2_0 R l c
  · exact cc_embed2_1 R l c
  · exact cc_embed2_2 R l c
  · exact cc_embed2_3 R l c
  · exact cc_embed2_4 R l c
  · exact cc_embed2_5 R l c
  · exact cc_embed2_6 R l c
  · exact cc_embed2_7 R l c
  · exact cc_embed2_8 R l c
  · exact cc_embed2_9 R l c


theorem A_embed2 (z : ℝ) (r c : Fin 10) :
  A48 z (emb2 r) (emb2 c) = aa2 z r c := by
  simp only [A48, aa2, sc, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [show Cj l (emb2 r) (emb2 c) = _ from cc_embed2 raw l r c]

theorem B_embed2 (z : ℝ) (r c : Fin 10) :
  B48 z (emb2 r) (emb2 c) = bb2 z r c := by
  simp only [B48, bb2, sc, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [show Cj l (emb2 r) (emb2 c) = _ from cc_embed2 raw l r c]

set_option maxHeartbeats 800000 in
theorem cc_row44 (R : Fin 8 → List (List (List ℚ))) (l : Fin 8) (j : Fin 48) :
  cc R l 44 j = (if j = 2 then (((((R 2).getD l.val []).getD 9 []).getD 0 0 : ℚ) : ℝ) else 0) + (if j = 4 then (((((R 2).getD l.val []).getD 9 []).getD 1 0 : ℚ) : ℝ) else 0) + (if j = 11 then (((((R 2).getD l.val []).getD 9 []).getD 2 0 : ℚ) : ℝ) else 0) + (if j = 12 then (((((R 2).getD l.val []).getD 9 []).getD 3 0 : ℚ) : ℝ) else 0) + (if j = 19 then (((((R 2).getD l.val []).getD 9 []).getD 4 0 : ℚ) : ℝ) else 0) + (if j = 25 then (((((R 2).getD l.val []).getD 9 []).getD 5 0 : ℚ) : ℝ) else 0) + (if j = 29 then (((((R 2).getD l.val []).getD 9 []).getD 6 0 : ℚ) : ℝ) else 0) + (if j = 34 then (((((R 2).getD l.val []).getD 9 []).getD 7 0 : ℚ) : ℝ) else 0) + (if j = 39 then (((((R 2).getD l.val []).getD 9 []).getD 8 0 : ℚ) : ℝ) else 0) + (if j = 44 then (((((R 2).getD l.val []).getD 9 []).getD 9 0 : ℚ) : ℝ) else 0) := by
  fin_cases j <;> simp (config := { decide := true }) [cc, idx, Fin.sum_univ_eight, Fin.ext_iff, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem sum_row44 (w : Fin 8 → ℝ) (R : Fin 8 → List (List (List ℚ))) (j : Fin 48) :
  (∑ l : Fin 8, w l * cc R l 44 j) = (if j = 2 then sc w R 2 9 0 else 0) + (if j = 4 then sc w R 2 9 1 else 0) + (if j = 11 then sc w R 2 9 2 else 0) + (if j = 12 then sc w R 2 9 3 else 0) + (if j = 19 then sc w R 2 9 4 else 0) + (if j = 25 then sc w R 2 9 5 else 0) + (if j = 29 then sc w R 2 9 6 else 0) + (if j = 34 then sc w R 2 9 7 else 0) + (if j = 39 then sc w R 2 9 8 else 0) + (if j = 44 then sc w R 2 9 9 else 0) := by
  simp only [cc_row44]
  fin_cases j <;> simp (config := { decide := true }) [sc, Fin.sum_univ_eight, Fin.ext_iff, Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem A_row44 (z : ℝ) (j : Fin 48) : A48 z 44 j = (if j = 2 then aa2 z 9 0 else 0) + (if j = 4 then aa2 z 9 1 else 0) + (if j = 11 then aa2 z 9 2 else 0) + (if j = 12 then aa2 z 9 3 else 0) + (if j = 19 then aa2 z 9 4 else 0) + (if j = 25 then aa2 z 9 5 else 0) + (if j = 29 then aa2 z 9 6 else 0) + (if j = 34 then aa2 z 9 7 else 0) + (if j = 39 then aa2 z 9 8 else 0) + (if j = 44 then aa2 z 9 9 else 0) := by
  exact sum_row44 (fun l => e z ^ l.val * d z ^ (7-l.val)) raw j

theorem ap2_0_0 (z : ℝ) : A48 z 2 2 = aa2 z 0 0 := A_embed2 z 0 0

theorem ap2_0_1 (z : ℝ) : A48 z 2 4 = aa2 z 0 1 := A_embed2 z 0 1

theorem ap2_0_2 (z : ℝ) : A48 z 2 11 = aa2 z 0 2 := A_embed2 z 0 2

theorem ap2_0_3 (z : ℝ) : A48 z 2 12 = aa2 z 0 3 := A_embed2 z 0 3

theorem ap2_0_4 (z : ℝ) : A48 z 2 19 = aa2 z 0 4 := A_embed2 z 0 4

theorem ap2_0_5 (z : ℝ) : A48 z 2 25 = aa2 z 0 5 := A_embed2 z 0 5

theorem ap2_0_6 (z : ℝ) : A48 z 2 29 = aa2 z 0 6 := A_embed2 z 0 6

theorem ap2_0_7 (z : ℝ) : A48 z 2 34 = aa2 z 0 7 := A_embed2 z 0 7

theorem ap2_0_8 (z : ℝ) : A48 z 2 39 = aa2 z 0 8 := A_embed2 z 0 8

theorem ap2_0_9 (z : ℝ) : A48 z 2 44 = aa2 z 0 9 := A_embed2 z 0 9

theorem ap2_1_0 (z : ℝ) : A48 z 4 2 = aa2 z 1 0 := A_embed2 z 1 0

theorem ap2_1_1 (z : ℝ) : A48 z 4 4 = aa2 z 1 1 := A_embed2 z 1 1

theorem ap2_1_2 (z : ℝ) : A48 z 4 11 = aa2 z 1 2 := A_embed2 z 1 2

theorem ap2_1_3 (z : ℝ) : A48 z 4 12 = aa2 z 1 3 := A_embed2 z 1 3

theorem ap2_1_4 (z : ℝ) : A48 z 4 19 = aa2 z 1 4 := A_embed2 z 1 4

theorem ap2_1_5 (z : ℝ) : A48 z 4 25 = aa2 z 1 5 := A_embed2 z 1 5

theorem ap2_1_6 (z : ℝ) : A48 z 4 29 = aa2 z 1 6 := A_embed2 z 1 6

theorem ap2_1_7 (z : ℝ) : A48 z 4 34 = aa2 z 1 7 := A_embed2 z 1 7

theorem ap2_1_8 (z : ℝ) : A48 z 4 39 = aa2 z 1 8 := A_embed2 z 1 8

theorem ap2_1_9 (z : ℝ) : A48 z 4 44 = aa2 z 1 9 := A_embed2 z 1 9

theorem ap2_2_0 (z : ℝ) : A48 z 11 2 = aa2 z 2 0 := A_embed2 z 2 0

theorem ap2_2_1 (z : ℝ) : A48 z 11 4 = aa2 z 2 1 := A_embed2 z 2 1

theorem ap2_2_2 (z : ℝ) : A48 z 11 11 = aa2 z 2 2 := A_embed2 z 2 2

theorem ap2_2_3 (z : ℝ) : A48 z 11 12 = aa2 z 2 3 := A_embed2 z 2 3

theorem ap2_2_4 (z : ℝ) : A48 z 11 19 = aa2 z 2 4 := A_embed2 z 2 4

theorem ap2_2_5 (z : ℝ) : A48 z 11 25 = aa2 z 2 5 := A_embed2 z 2 5

theorem ap2_2_6 (z : ℝ) : A48 z 11 29 = aa2 z 2 6 := A_embed2 z 2 6

theorem ap2_2_7 (z : ℝ) : A48 z 11 34 = aa2 z 2 7 := A_embed2 z 2 7

theorem ap2_2_8 (z : ℝ) : A48 z 11 39 = aa2 z 2 8 := A_embed2 z 2 8

theorem ap2_2_9 (z : ℝ) : A48 z 11 44 = aa2 z 2 9 := A_embed2 z 2 9

theorem ap2_3_0 (z : ℝ) : A48 z 12 2 = aa2 z 3 0 := A_embed2 z 3 0

theorem ap2_3_1 (z : ℝ) : A48 z 12 4 = aa2 z 3 1 := A_embed2 z 3 1

theorem ap2_3_2 (z : ℝ) : A48 z 12 11 = aa2 z 3 2 := A_embed2 z 3 2

theorem ap2_3_3 (z : ℝ) : A48 z 12 12 = aa2 z 3 3 := A_embed2 z 3 3

theorem ap2_3_4 (z : ℝ) : A48 z 12 19 = aa2 z 3 4 := A_embed2 z 3 4

theorem ap2_3_5 (z : ℝ) : A48 z 12 25 = aa2 z 3 5 := A_embed2 z 3 5

theorem ap2_3_6 (z : ℝ) : A48 z 12 29 = aa2 z 3 6 := A_embed2 z 3 6

theorem ap2_3_7 (z : ℝ) : A48 z 12 34 = aa2 z 3 7 := A_embed2 z 3 7

theorem ap2_3_8 (z : ℝ) : A48 z 12 39 = aa2 z 3 8 := A_embed2 z 3 8

theorem ap2_3_9 (z : ℝ) : A48 z 12 44 = aa2 z 3 9 := A_embed2 z 3 9

theorem ap2_4_0 (z : ℝ) : A48 z 19 2 = aa2 z 4 0 := A_embed2 z 4 0

theorem ap2_4_1 (z : ℝ) : A48 z 19 4 = aa2 z 4 1 := A_embed2 z 4 1

theorem ap2_4_2 (z : ℝ) : A48 z 19 11 = aa2 z 4 2 := A_embed2 z 4 2

theorem ap2_4_3 (z : ℝ) : A48 z 19 12 = aa2 z 4 3 := A_embed2 z 4 3

theorem ap2_4_4 (z : ℝ) : A48 z 19 19 = aa2 z 4 4 := A_embed2 z 4 4

theorem ap2_4_5 (z : ℝ) : A48 z 19 25 = aa2 z 4 5 := A_embed2 z 4 5

theorem ap2_4_6 (z : ℝ) : A48 z 19 29 = aa2 z 4 6 := A_embed2 z 4 6

theorem ap2_4_7 (z : ℝ) : A48 z 19 34 = aa2 z 4 7 := A_embed2 z 4 7

theorem ap2_4_8 (z : ℝ) : A48 z 19 39 = aa2 z 4 8 := A_embed2 z 4 8

theorem ap2_4_9 (z : ℝ) : A48 z 19 44 = aa2 z 4 9 := A_embed2 z 4 9

theorem ap2_5_0 (z : ℝ) : A48 z 25 2 = aa2 z 5 0 := A_embed2 z 5 0

theorem ap2_5_1 (z : ℝ) : A48 z 25 4 = aa2 z 5 1 := A_embed2 z 5 1

theorem ap2_5_2 (z : ℝ) : A48 z 25 11 = aa2 z 5 2 := A_embed2 z 5 2

theorem ap2_5_3 (z : ℝ) : A48 z 25 12 = aa2 z 5 3 := A_embed2 z 5 3

theorem ap2_5_4 (z : ℝ) : A48 z 25 19 = aa2 z 5 4 := A_embed2 z 5 4

theorem ap2_5_5 (z : ℝ) : A48 z 25 25 = aa2 z 5 5 := A_embed2 z 5 5

theorem ap2_5_6 (z : ℝ) : A48 z 25 29 = aa2 z 5 6 := A_embed2 z 5 6

theorem ap2_5_7 (z : ℝ) : A48 z 25 34 = aa2 z 5 7 := A_embed2 z 5 7

theorem ap2_5_8 (z : ℝ) : A48 z 25 39 = aa2 z 5 8 := A_embed2 z 5 8

theorem ap2_5_9 (z : ℝ) : A48 z 25 44 = aa2 z 5 9 := A_embed2 z 5 9

theorem ap2_6_0 (z : ℝ) : A48 z 29 2 = aa2 z 6 0 := A_embed2 z 6 0

theorem ap2_6_1 (z : ℝ) : A48 z 29 4 = aa2 z 6 1 := A_embed2 z 6 1

theorem ap2_6_2 (z : ℝ) : A48 z 29 11 = aa2 z 6 2 := A_embed2 z 6 2

theorem ap2_6_3 (z : ℝ) : A48 z 29 12 = aa2 z 6 3 := A_embed2 z 6 3

theorem ap2_6_4 (z : ℝ) : A48 z 29 19 = aa2 z 6 4 := A_embed2 z 6 4

theorem ap2_6_5 (z : ℝ) : A48 z 29 25 = aa2 z 6 5 := A_embed2 z 6 5

theorem ap2_6_6 (z : ℝ) : A48 z 29 29 = aa2 z 6 6 := A_embed2 z 6 6

theorem ap2_6_7 (z : ℝ) : A48 z 29 34 = aa2 z 6 7 := A_embed2 z 6 7

theorem ap2_6_8 (z : ℝ) : A48 z 29 39 = aa2 z 6 8 := A_embed2 z 6 8

theorem ap2_6_9 (z : ℝ) : A48 z 29 44 = aa2 z 6 9 := A_embed2 z 6 9

theorem ap2_7_0 (z : ℝ) : A48 z 34 2 = aa2 z 7 0 := A_embed2 z 7 0

theorem ap2_7_1 (z : ℝ) : A48 z 34 4 = aa2 z 7 1 := A_embed2 z 7 1

theorem ap2_7_2 (z : ℝ) : A48 z 34 11 = aa2 z 7 2 := A_embed2 z 7 2

theorem ap2_7_3 (z : ℝ) : A48 z 34 12 = aa2 z 7 3 := A_embed2 z 7 3

theorem ap2_7_4 (z : ℝ) : A48 z 34 19 = aa2 z 7 4 := A_embed2 z 7 4

theorem ap2_7_5 (z : ℝ) : A48 z 34 25 = aa2 z 7 5 := A_embed2 z 7 5

theorem ap2_7_6 (z : ℝ) : A48 z 34 29 = aa2 z 7 6 := A_embed2 z 7 6

theorem ap2_7_7 (z : ℝ) : A48 z 34 34 = aa2 z 7 7 := A_embed2 z 7 7

theorem ap2_7_8 (z : ℝ) : A48 z 34 39 = aa2 z 7 8 := A_embed2 z 7 8

theorem ap2_7_9 (z : ℝ) : A48 z 34 44 = aa2 z 7 9 := A_embed2 z 7 9

theorem ap2_8_0 (z : ℝ) : A48 z 39 2 = aa2 z 8 0 := A_embed2 z 8 0

theorem ap2_8_1 (z : ℝ) : A48 z 39 4 = aa2 z 8 1 := A_embed2 z 8 1

theorem ap2_8_2 (z : ℝ) : A48 z 39 11 = aa2 z 8 2 := A_embed2 z 8 2

theorem ap2_8_3 (z : ℝ) : A48 z 39 12 = aa2 z 8 3 := A_embed2 z 8 3

theorem ap2_8_4 (z : ℝ) : A48 z 39 19 = aa2 z 8 4 := A_embed2 z 8 4

theorem ap2_8_5 (z : ℝ) : A48 z 39 25 = aa2 z 8 5 := A_embed2 z 8 5

theorem ap2_8_6 (z : ℝ) : A48 z 39 29 = aa2 z 8 6 := A_embed2 z 8 6

theorem ap2_8_7 (z : ℝ) : A48 z 39 34 = aa2 z 8 7 := A_embed2 z 8 7

theorem ap2_8_8 (z : ℝ) : A48 z 39 39 = aa2 z 8 8 := A_embed2 z 8 8

theorem ap2_8_9 (z : ℝ) : A48 z 39 44 = aa2 z 8 9 := A_embed2 z 8 9

theorem ap2_9_0 (z : ℝ) : A48 z 44 2 = aa2 z 9 0 := A_embed2 z 9 0

theorem ap2_9_1 (z : ℝ) : A48 z 44 4 = aa2 z 9 1 := A_embed2 z 9 1

theorem ap2_9_2 (z : ℝ) : A48 z 44 11 = aa2 z 9 2 := A_embed2 z 9 2

theorem ap2_9_3 (z : ℝ) : A48 z 44 12 = aa2 z 9 3 := A_embed2 z 9 3

theorem ap2_9_4 (z : ℝ) : A48 z 44 19 = aa2 z 9 4 := A_embed2 z 9 4

theorem ap2_9_5 (z : ℝ) : A48 z 44 25 = aa2 z 9 5 := A_embed2 z 9 5

theorem ap2_9_6 (z : ℝ) : A48 z 44 29 = aa2 z 9 6 := A_embed2 z 9 6

theorem ap2_9_7 (z : ℝ) : A48 z 44 34 = aa2 z 9 7 := A_embed2 z 9 7

theorem ap2_9_8 (z : ℝ) : A48 z 44 39 = aa2 z 9 8 := A_embed2 z 9 8

theorem ap2_9_9 (z : ℝ) : A48 z 44 44 = aa2 z 9 9 := A_embed2 z 9 9

theorem bp2_0 (z : ℝ) : B48 z 44 2 = bb2 z 9 0 := B_embed2 z 9 0

theorem bp2_1 (z : ℝ) : B48 z 44 4 = bb2 z 9 1 := B_embed2 z 9 1

theorem bp2_2 (z : ℝ) : B48 z 44 11 = bb2 z 9 2 := B_embed2 z 9 2

theorem bp2_3 (z : ℝ) : B48 z 44 12 = bb2 z 9 3 := B_embed2 z 9 3

theorem bp2_4 (z : ℝ) : B48 z 44 19 = bb2 z 9 4 := B_embed2 z 9 4

theorem bp2_5 (z : ℝ) : B48 z 44 25 = bb2 z 9 5 := B_embed2 z 9 5

theorem bp2_6 (z : ℝ) : B48 z 44 29 = bb2 z 9 6 := B_embed2 z 9 6

theorem bp2_7 (z : ℝ) : B48 z 44 34 = bb2 z 9 7 := B_embed2 z 9 7

theorem bp2_8 (z : ℝ) : B48 z 44 39 = bb2 z 9 8 := B_embed2 z 9 8

theorem bp2_9 (z : ℝ) : B48 z 44 44 = bb2 z 9 9 := B_embed2 z 9 9

end Dense20967

import CPhysUnit557RawResidualExpansion240
import CPhysUnit557ConcreteCorrection239Values
import CPhysMeridianQuarticNormalForm237
import CPhysUnit557Rows08_09Core272
import CPhysUnit557Rows08_09Lambda272
import CPhysUnit557Rows08_09DenseCorrection272
import CPhysUnit557Rows08_09Q272
import Cert557
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace Dense09WeightsBa4ea8
open CPhysUnit557Rows08_09Clearing272

theorem indicator_add (p : Prop) [Decidable p] (x y : ℝ) : (if p then x+y else 0) = (if p then x else 0) + (if p then y else 0) := by split_ifs <;> ring
noncomputable def d (z : ℝ) : ℝ := 1 + z^2
noncomputable def e (z : ℝ) : ℝ := 4*z-d z
noncomputable def A48 (z : ℝ) : Mat48 := ∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) • Cj l
noncomputable def B48 (z : ℝ) : Mat48 := ∑ l : Fin 8, (2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) • Cj l
noncomputable def v0_0 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-25061 / 1000000 : ℝ) + (w 1) * (59509 / 1000000 : ℝ) + (w 2) * (26619 / 1000000 : ℝ) + (w 3) * (12507 / 1000000 : ℝ) + (w 4) * (-1167 / 250000 : ℝ) + (w 5) * (-3943 / 1000000 : ℝ) + (w 6) * (-98 / 15625 : ℝ) + (w 7) * (-1241 / 250000 : ℝ)
noncomputable def v0_9 (w : Fin 8 → ℝ) : ℝ := (w 0) * (27071 / 250000 : ℝ) + (w 1) * (-214281 / 1000000 : ℝ) + (w 2) * (-33713 / 1000000 : ℝ) + (w 3) * (-59857 / 1000000 : ℝ) + (w 4) * (72843 / 1000000 : ℝ) + (w 5) * (2577 / 100000 : ℝ) + (w 6) * (48439 / 1000000 : ℝ) + (w 7) * (30411 / 1000000 : ℝ)
noncomputable def v0_14 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-22527 / 200000 : ℝ) + (w 1) * (4213 / 62500 : ℝ) + (w 2) * (5047 / 500000 : ℝ) + (w 3) * (44533 / 1000000 : ℝ) + (w 4) * (-16459 / 1000000 : ℝ) + (w 5) * (5393 / 1000000 : ℝ) + (w 6) * (-863 / 125000 : ℝ) + (w 7) * (1451 / 1000000 : ℝ)
noncomputable def v0_16 (w : Fin 8 → ℝ) : ℝ := (w 0) * (22527 / 200000 : ℝ) + (w 1) * (-4213 / 62500 : ℝ) + (w 2) * (-5047 / 500000 : ℝ) + (w 3) * (-44533 / 1000000 : ℝ) + (w 4) * (16459 / 1000000 : ℝ) + (w 5) * (-5393 / 1000000 : ℝ) + (w 6) * (863 / 125000 : ℝ) + (w 7) * (-1451 / 1000000 : ℝ)
noncomputable def v0_27 (w : Fin 8 → ℝ) : ℝ := (w 0) * (25061 / 1000000 : ℝ) + (w 1) * (-59509 / 1000000 : ℝ) + (w 2) * (-26619 / 1000000 : ℝ) + (w 3) * (-12507 / 1000000 : ℝ) + (w 4) * (1167 / 250000 : ℝ) + (w 5) * (3943 / 1000000 : ℝ) + (w 6) * (98 / 15625 : ℝ) + (w 7) * (1241 / 250000 : ℝ)
noncomputable def v0_37 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-22527 / 200000 : ℝ) + (w 1) * (4213 / 62500 : ℝ) + (w 2) * (5047 / 500000 : ℝ) + (w 3) * (44533 / 1000000 : ℝ) + (w 4) * (-16459 / 1000000 : ℝ) + (w 5) * (5393 / 1000000 : ℝ) + (w 6) * (-863 / 125000 : ℝ) + (w 7) * (1451 / 1000000 : ℝ)
noncomputable def v0_41 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-22527 / 200000 : ℝ) + (w 1) * (4213 / 62500 : ℝ) + (w 2) * (5047 / 500000 : ℝ) + (w 3) * (44533 / 1000000 : ℝ) + (w 4) * (-16459 / 1000000 : ℝ) + (w 5) * (5393 / 1000000 : ℝ) + (w 6) * (-863 / 125000 : ℝ) + (w 7) * (1451 / 1000000 : ℝ)
noncomputable def v0_42 (w : Fin 8 → ℝ) : ℝ := (w 0) * (27071 / 250000 : ℝ) + (w 1) * (-214281 / 1000000 : ℝ) + (w 2) * (-33713 / 1000000 : ℝ) + (w 3) * (-59857 / 1000000 : ℝ) + (w 4) * (72843 / 1000000 : ℝ) + (w 5) * (2577 / 100000 : ℝ) + (w 6) * (48439 / 1000000 : ℝ) + (w 7) * (30411 / 1000000 : ℝ)

theorem weighted_0 (w : Fin 8 → ℝ) (j : Fin 48) :
    (∑ l : Fin 8, w l • Cj l) 0 j = (if j = 0 then v0_0 w else 0) + (if j = 9 then v0_9 w else 0) + (if j = 14 then v0_14 w else 0) + (if j = 16 then v0_16 w else 0) + (if j = 27 then v0_27 w else 0) + (if j = 37 then v0_37 w else 0) + (if j = 41 then v0_41 w else 0) + (if j = 42 then v0_42 w else 0) := by
  simp only [Matrix.sum_apply]
  simp only [sum8, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Cj_0_dense_0, Cj_1_dense_0, Cj_2_dense_0, Cj_3_dense_0, Cj_4_dense_0, Cj_5_dense_0, Cj_6_dense_0, Cj_7_dense_0]
  simp only [v0_0, v0_9, v0_14, v0_16, v0_27, v0_37, v0_41, v0_42, indicator_add, mul_add, mul_ite, mul_zero]
  ring

theorem A_row_0 (z : ℝ) (j : Fin 48) : A48 z 0 j = (if j = 0 then v0_0 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 9 then v0_9 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 14 then v0_14 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 16 then v0_16 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 27 then v0_27 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 37 then v0_37 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 41 then v0_41 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 42 then v0_42 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) := weighted_0 _ _
noncomputable def v9_0 (w : Fin 8 → ℝ) : ℝ := (w 0) * (27071 / 250000 : ℝ) + (w 1) * (-214281 / 1000000 : ℝ) + (w 2) * (-33713 / 1000000 : ℝ) + (w 3) * (-59857 / 1000000 : ℝ) + (w 4) * (72843 / 1000000 : ℝ) + (w 5) * (2577 / 100000 : ℝ) + (w 6) * (48439 / 1000000 : ℝ) + (w 7) * (30411 / 1000000 : ℝ)
noncomputable def v9_9 (w : Fin 8 → ℝ) : ℝ := (w 0) * (134731 / 500000 : ℝ) + (w 1) * (486087 / 1000000 : ℝ) + (w 2) * (-431311 / 500000 : ℝ) + (w 3) * (792249 / 1000000 : ℝ) + (w 4) * (-112287 / 200000 : ℝ) + (w 5) * (1419 / 6250 : ℝ) + (w 6) * (-11751 / 100000 : ℝ) + (w 7) * (18111 / 250000 : ℝ)
noncomputable def v9_14 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-25911 / 1000000 : ℝ) + (w 1) * (-48017 / 200000 : ℝ) + (w 2) * (58747 / 125000 : ℝ) + (w 3) * (-79573 / 200000 : ℝ) + (w 4) * (138297 / 500000 : ℝ) + (w 5) * (-97863 / 1000000 : ℝ) + (w 6) * (932 / 15625 : ℝ) + (w 7) * (-29149 / 500000 : ℝ)
noncomputable def v9_16 (w : Fin 8 → ℝ) : ℝ := (w 0) * (25911 / 1000000 : ℝ) + (w 1) * (48017 / 200000 : ℝ) + (w 2) * (-58747 / 125000 : ℝ) + (w 3) * (79573 / 200000 : ℝ) + (w 4) * (-138297 / 500000 : ℝ) + (w 5) * (97863 / 1000000 : ℝ) + (w 6) * (-932 / 15625 : ℝ) + (w 7) * (29149 / 500000 : ℝ)
noncomputable def v9_27 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-27071 / 250000 : ℝ) + (w 1) * (214281 / 1000000 : ℝ) + (w 2) * (33713 / 1000000 : ℝ) + (w 3) * (59857 / 1000000 : ℝ) + (w 4) * (-72843 / 1000000 : ℝ) + (w 5) * (-2577 / 100000 : ℝ) + (w 6) * (-48439 / 1000000 : ℝ) + (w 7) * (-30411 / 1000000 : ℝ)
noncomputable def v9_37 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-25911 / 1000000 : ℝ) + (w 1) * (-48017 / 200000 : ℝ) + (w 2) * (58747 / 125000 : ℝ) + (w 3) * (-79573 / 200000 : ℝ) + (w 4) * (138297 / 500000 : ℝ) + (w 5) * (-97863 / 1000000 : ℝ) + (w 6) * (932 / 15625 : ℝ) + (w 7) * (-29149 / 500000 : ℝ)
noncomputable def v9_41 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-25911 / 1000000 : ℝ) + (w 1) * (-48017 / 200000 : ℝ) + (w 2) * (58747 / 125000 : ℝ) + (w 3) * (-79573 / 200000 : ℝ) + (w 4) * (138297 / 500000 : ℝ) + (w 5) * (-97863 / 1000000 : ℝ) + (w 6) * (932 / 15625 : ℝ) + (w 7) * (-29149 / 500000 : ℝ)
noncomputable def v9_42 (w : Fin 8 → ℝ) : ℝ := (w 0) * (134731 / 500000 : ℝ) + (w 1) * (486087 / 1000000 : ℝ) + (w 2) * (-431311 / 500000 : ℝ) + (w 3) * (792249 / 1000000 : ℝ) + (w 4) * (-112287 / 200000 : ℝ) + (w 5) * (1419 / 6250 : ℝ) + (w 6) * (-11751 / 100000 : ℝ) + (w 7) * (18111 / 250000 : ℝ)

theorem weighted_9 (w : Fin 8 → ℝ) (j : Fin 48) :
    (∑ l : Fin 8, w l • Cj l) 9 j = (if j = 0 then v9_0 w else 0) + (if j = 9 then v9_9 w else 0) + (if j = 14 then v9_14 w else 0) + (if j = 16 then v9_16 w else 0) + (if j = 27 then v9_27 w else 0) + (if j = 37 then v9_37 w else 0) + (if j = 41 then v9_41 w else 0) + (if j = 42 then v9_42 w else 0) := by
  simp only [Matrix.sum_apply]
  simp only [sum8, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Cj_0_dense_9, Cj_1_dense_9, Cj_2_dense_9, Cj_3_dense_9, Cj_4_dense_9, Cj_5_dense_9, Cj_6_dense_9, Cj_7_dense_9]
  simp only [v9_0, v9_9, v9_14, v9_16, v9_27, v9_37, v9_41, v9_42, indicator_add, mul_add, mul_ite, mul_zero]
  ring

theorem A_row_9 (z : ℝ) (j : Fin 48) : A48 z 9 j = (if j = 0 then v9_0 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 9 then v9_9 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 14 then v9_14 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 16 then v9_16 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 27 then v9_27 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 37 then v9_37 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 41 then v9_41 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 42 then v9_42 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) := weighted_9 _ _
noncomputable def v14_0 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-22527 / 200000 : ℝ) + (w 1) * (4213 / 62500 : ℝ) + (w 2) * (5047 / 500000 : ℝ) + (w 3) * (44533 / 1000000 : ℝ) + (w 4) * (-16459 / 1000000 : ℝ) + (w 5) * (5393 / 1000000 : ℝ) + (w 6) * (-863 / 125000 : ℝ) + (w 7) * (1451 / 1000000 : ℝ)
noncomputable def v14_9 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-25911 / 1000000 : ℝ) + (w 1) * (-48017 / 200000 : ℝ) + (w 2) * (58747 / 125000 : ℝ) + (w 3) * (-79573 / 200000 : ℝ) + (w 4) * (138297 / 500000 : ℝ) + (w 5) * (-97863 / 1000000 : ℝ) + (w 6) * (932 / 15625 : ℝ) + (w 7) * (-29149 / 500000 : ℝ)
noncomputable def v14_14 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-9411 / 1000000 : ℝ) + (w 1) * (26939 / 200000 : ℝ) + (w 2) * (-246317 / 1000000 : ℝ) + (w 3) * (205049 / 1000000 : ℝ) + (w 4) * (-130493 / 1000000 : ℝ) + (w 5) * (5019 / 125000 : ℝ) + (w 6) * (-45601 / 1000000 : ℝ) + (w 7) * (5313 / 1000000 : ℝ)
noncomputable def v14_16 (w : Fin 8 → ℝ) : ℝ := (w 0) * (9411 / 1000000 : ℝ) + (w 1) * (-26939 / 200000 : ℝ) + (w 2) * (246317 / 1000000 : ℝ) + (w 3) * (-205049 / 1000000 : ℝ) + (w 4) * (130493 / 1000000 : ℝ) + (w 5) * (-5019 / 125000 : ℝ) + (w 6) * (45601 / 1000000 : ℝ) + (w 7) * (-5313 / 1000000 : ℝ)
noncomputable def v14_27 (w : Fin 8 → ℝ) : ℝ := (w 0) * (22527 / 200000 : ℝ) + (w 1) * (-4213 / 62500 : ℝ) + (w 2) * (-5047 / 500000 : ℝ) + (w 3) * (-44533 / 1000000 : ℝ) + (w 4) * (16459 / 1000000 : ℝ) + (w 5) * (-5393 / 1000000 : ℝ) + (w 6) * (863 / 125000 : ℝ) + (w 7) * (-1451 / 1000000 : ℝ)
noncomputable def v14_37 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-9411 / 1000000 : ℝ) + (w 1) * (26939 / 200000 : ℝ) + (w 2) * (-246317 / 1000000 : ℝ) + (w 3) * (205049 / 1000000 : ℝ) + (w 4) * (-130493 / 1000000 : ℝ) + (w 5) * (5019 / 125000 : ℝ) + (w 6) * (-45601 / 1000000 : ℝ) + (w 7) * (5313 / 1000000 : ℝ)
noncomputable def v14_41 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-9411 / 1000000 : ℝ) + (w 1) * (26939 / 200000 : ℝ) + (w 2) * (-246317 / 1000000 : ℝ) + (w 3) * (205049 / 1000000 : ℝ) + (w 4) * (-130493 / 1000000 : ℝ) + (w 5) * (5019 / 125000 : ℝ) + (w 6) * (-45601 / 1000000 : ℝ) + (w 7) * (5313 / 1000000 : ℝ)
noncomputable def v14_42 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-25911 / 1000000 : ℝ) + (w 1) * (-48017 / 200000 : ℝ) + (w 2) * (58747 / 125000 : ℝ) + (w 3) * (-79573 / 200000 : ℝ) + (w 4) * (138297 / 500000 : ℝ) + (w 5) * (-97863 / 1000000 : ℝ) + (w 6) * (932 / 15625 : ℝ) + (w 7) * (-29149 / 500000 : ℝ)

theorem weighted_14 (w : Fin 8 → ℝ) (j : Fin 48) :
    (∑ l : Fin 8, w l • Cj l) 14 j = (if j = 0 then v14_0 w else 0) + (if j = 9 then v14_9 w else 0) + (if j = 14 then v14_14 w else 0) + (if j = 16 then v14_16 w else 0) + (if j = 27 then v14_27 w else 0) + (if j = 37 then v14_37 w else 0) + (if j = 41 then v14_41 w else 0) + (if j = 42 then v14_42 w else 0) := by
  simp only [Matrix.sum_apply]
  simp only [sum8, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Cj_0_dense_14, Cj_1_dense_14, Cj_2_dense_14, Cj_3_dense_14, Cj_4_dense_14, Cj_5_dense_14, Cj_6_dense_14, Cj_7_dense_14]
  simp only [v14_0, v14_9, v14_14, v14_16, v14_27, v14_37, v14_41, v14_42, indicator_add, mul_add, mul_ite, mul_zero]
  ring

theorem A_row_14 (z : ℝ) (j : Fin 48) : A48 z 14 j = (if j = 0 then v14_0 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 9 then v14_9 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 14 then v14_14 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 16 then v14_16 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 27 then v14_27 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 37 then v14_37 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 41 then v14_41 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 42 then v14_42 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) := weighted_14 _ _
noncomputable def v16_0 (w : Fin 8 → ℝ) : ℝ := (w 0) * (22527 / 200000 : ℝ) + (w 1) * (-4213 / 62500 : ℝ) + (w 2) * (-5047 / 500000 : ℝ) + (w 3) * (-44533 / 1000000 : ℝ) + (w 4) * (16459 / 1000000 : ℝ) + (w 5) * (-5393 / 1000000 : ℝ) + (w 6) * (863 / 125000 : ℝ) + (w 7) * (-1451 / 1000000 : ℝ)
noncomputable def v16_9 (w : Fin 8 → ℝ) : ℝ := (w 0) * (25911 / 1000000 : ℝ) + (w 1) * (48017 / 200000 : ℝ) + (w 2) * (-58747 / 125000 : ℝ) + (w 3) * (79573 / 200000 : ℝ) + (w 4) * (-138297 / 500000 : ℝ) + (w 5) * (97863 / 1000000 : ℝ) + (w 6) * (-932 / 15625 : ℝ) + (w 7) * (29149 / 500000 : ℝ)
noncomputable def v16_14 (w : Fin 8 → ℝ) : ℝ := (w 0) * (9411 / 1000000 : ℝ) + (w 1) * (-26939 / 200000 : ℝ) + (w 2) * (246317 / 1000000 : ℝ) + (w 3) * (-205049 / 1000000 : ℝ) + (w 4) * (130493 / 1000000 : ℝ) + (w 5) * (-5019 / 125000 : ℝ) + (w 6) * (45601 / 1000000 : ℝ) + (w 7) * (-5313 / 1000000 : ℝ)
noncomputable def v16_16 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-9411 / 1000000 : ℝ) + (w 1) * (26939 / 200000 : ℝ) + (w 2) * (-246317 / 1000000 : ℝ) + (w 3) * (205049 / 1000000 : ℝ) + (w 4) * (-130493 / 1000000 : ℝ) + (w 5) * (5019 / 125000 : ℝ) + (w 6) * (-45601 / 1000000 : ℝ) + (w 7) * (5313 / 1000000 : ℝ)
noncomputable def v16_27 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-22527 / 200000 : ℝ) + (w 1) * (4213 / 62500 : ℝ) + (w 2) * (5047 / 500000 : ℝ) + (w 3) * (44533 / 1000000 : ℝ) + (w 4) * (-16459 / 1000000 : ℝ) + (w 5) * (5393 / 1000000 : ℝ) + (w 6) * (-863 / 125000 : ℝ) + (w 7) * (1451 / 1000000 : ℝ)
noncomputable def v16_37 (w : Fin 8 → ℝ) : ℝ := (w 0) * (9411 / 1000000 : ℝ) + (w 1) * (-26939 / 200000 : ℝ) + (w 2) * (246317 / 1000000 : ℝ) + (w 3) * (-205049 / 1000000 : ℝ) + (w 4) * (130493 / 1000000 : ℝ) + (w 5) * (-5019 / 125000 : ℝ) + (w 6) * (45601 / 1000000 : ℝ) + (w 7) * (-5313 / 1000000 : ℝ)
noncomputable def v16_41 (w : Fin 8 → ℝ) : ℝ := (w 0) * (9411 / 1000000 : ℝ) + (w 1) * (-26939 / 200000 : ℝ) + (w 2) * (246317 / 1000000 : ℝ) + (w 3) * (-205049 / 1000000 : ℝ) + (w 4) * (130493 / 1000000 : ℝ) + (w 5) * (-5019 / 125000 : ℝ) + (w 6) * (45601 / 1000000 : ℝ) + (w 7) * (-5313 / 1000000 : ℝ)
noncomputable def v16_42 (w : Fin 8 → ℝ) : ℝ := (w 0) * (25911 / 1000000 : ℝ) + (w 1) * (48017 / 200000 : ℝ) + (w 2) * (-58747 / 125000 : ℝ) + (w 3) * (79573 / 200000 : ℝ) + (w 4) * (-138297 / 500000 : ℝ) + (w 5) * (97863 / 1000000 : ℝ) + (w 6) * (-932 / 15625 : ℝ) + (w 7) * (29149 / 500000 : ℝ)

theorem weighted_16 (w : Fin 8 → ℝ) (j : Fin 48) :
    (∑ l : Fin 8, w l • Cj l) 16 j = (if j = 0 then v16_0 w else 0) + (if j = 9 then v16_9 w else 0) + (if j = 14 then v16_14 w else 0) + (if j = 16 then v16_16 w else 0) + (if j = 27 then v16_27 w else 0) + (if j = 37 then v16_37 w else 0) + (if j = 41 then v16_41 w else 0) + (if j = 42 then v16_42 w else 0) := by
  simp only [Matrix.sum_apply]
  simp only [sum8, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Cj_0_dense_16, Cj_1_dense_16, Cj_2_dense_16, Cj_3_dense_16, Cj_4_dense_16, Cj_5_dense_16, Cj_6_dense_16, Cj_7_dense_16]
  simp only [v16_0, v16_9, v16_14, v16_16, v16_27, v16_37, v16_41, v16_42, indicator_add, mul_add, mul_ite, mul_zero]
  ring

theorem A_row_16 (z : ℝ) (j : Fin 48) : A48 z 16 j = (if j = 0 then v16_0 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 9 then v16_9 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 14 then v16_14 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 16 then v16_16 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 27 then v16_27 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 37 then v16_37 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 41 then v16_41 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 42 then v16_42 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) := weighted_16 _ _
noncomputable def v27_0 (w : Fin 8 → ℝ) : ℝ := (w 0) * (25061 / 1000000 : ℝ) + (w 1) * (-59509 / 1000000 : ℝ) + (w 2) * (-26619 / 1000000 : ℝ) + (w 3) * (-12507 / 1000000 : ℝ) + (w 4) * (1167 / 250000 : ℝ) + (w 5) * (3943 / 1000000 : ℝ) + (w 6) * (98 / 15625 : ℝ) + (w 7) * (1241 / 250000 : ℝ)
noncomputable def v27_9 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-27071 / 250000 : ℝ) + (w 1) * (214281 / 1000000 : ℝ) + (w 2) * (33713 / 1000000 : ℝ) + (w 3) * (59857 / 1000000 : ℝ) + (w 4) * (-72843 / 1000000 : ℝ) + (w 5) * (-2577 / 100000 : ℝ) + (w 6) * (-48439 / 1000000 : ℝ) + (w 7) * (-30411 / 1000000 : ℝ)
noncomputable def v27_14 (w : Fin 8 → ℝ) : ℝ := (w 0) * (22527 / 200000 : ℝ) + (w 1) * (-4213 / 62500 : ℝ) + (w 2) * (-5047 / 500000 : ℝ) + (w 3) * (-44533 / 1000000 : ℝ) + (w 4) * (16459 / 1000000 : ℝ) + (w 5) * (-5393 / 1000000 : ℝ) + (w 6) * (863 / 125000 : ℝ) + (w 7) * (-1451 / 1000000 : ℝ)
noncomputable def v27_16 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-22527 / 200000 : ℝ) + (w 1) * (4213 / 62500 : ℝ) + (w 2) * (5047 / 500000 : ℝ) + (w 3) * (44533 / 1000000 : ℝ) + (w 4) * (-16459 / 1000000 : ℝ) + (w 5) * (5393 / 1000000 : ℝ) + (w 6) * (-863 / 125000 : ℝ) + (w 7) * (1451 / 1000000 : ℝ)
noncomputable def v27_27 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-25061 / 1000000 : ℝ) + (w 1) * (59509 / 1000000 : ℝ) + (w 2) * (26619 / 1000000 : ℝ) + (w 3) * (12507 / 1000000 : ℝ) + (w 4) * (-1167 / 250000 : ℝ) + (w 5) * (-3943 / 1000000 : ℝ) + (w 6) * (-98 / 15625 : ℝ) + (w 7) * (-1241 / 250000 : ℝ)
noncomputable def v27_37 (w : Fin 8 → ℝ) : ℝ := (w 0) * (22527 / 200000 : ℝ) + (w 1) * (-4213 / 62500 : ℝ) + (w 2) * (-5047 / 500000 : ℝ) + (w 3) * (-44533 / 1000000 : ℝ) + (w 4) * (16459 / 1000000 : ℝ) + (w 5) * (-5393 / 1000000 : ℝ) + (w 6) * (863 / 125000 : ℝ) + (w 7) * (-1451 / 1000000 : ℝ)
noncomputable def v27_41 (w : Fin 8 → ℝ) : ℝ := (w 0) * (22527 / 200000 : ℝ) + (w 1) * (-4213 / 62500 : ℝ) + (w 2) * (-5047 / 500000 : ℝ) + (w 3) * (-44533 / 1000000 : ℝ) + (w 4) * (16459 / 1000000 : ℝ) + (w 5) * (-5393 / 1000000 : ℝ) + (w 6) * (863 / 125000 : ℝ) + (w 7) * (-1451 / 1000000 : ℝ)
noncomputable def v27_42 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-27071 / 250000 : ℝ) + (w 1) * (214281 / 1000000 : ℝ) + (w 2) * (33713 / 1000000 : ℝ) + (w 3) * (59857 / 1000000 : ℝ) + (w 4) * (-72843 / 1000000 : ℝ) + (w 5) * (-2577 / 100000 : ℝ) + (w 6) * (-48439 / 1000000 : ℝ) + (w 7) * (-30411 / 1000000 : ℝ)

theorem weighted_27 (w : Fin 8 → ℝ) (j : Fin 48) :
    (∑ l : Fin 8, w l • Cj l) 27 j = (if j = 0 then v27_0 w else 0) + (if j = 9 then v27_9 w else 0) + (if j = 14 then v27_14 w else 0) + (if j = 16 then v27_16 w else 0) + (if j = 27 then v27_27 w else 0) + (if j = 37 then v27_37 w else 0) + (if j = 41 then v27_41 w else 0) + (if j = 42 then v27_42 w else 0) := by
  simp only [Matrix.sum_apply]
  simp only [sum8, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Cj_0_dense_27, Cj_1_dense_27, Cj_2_dense_27, Cj_3_dense_27, Cj_4_dense_27, Cj_5_dense_27, Cj_6_dense_27, Cj_7_dense_27]
  simp only [v27_0, v27_9, v27_14, v27_16, v27_27, v27_37, v27_41, v27_42, indicator_add, mul_add, mul_ite, mul_zero]
  ring

theorem A_row_27 (z : ℝ) (j : Fin 48) : A48 z 27 j = (if j = 0 then v27_0 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 9 then v27_9 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 14 then v27_14 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 16 then v27_16 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 27 then v27_27 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 37 then v27_37 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 41 then v27_41 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 42 then v27_42 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) := weighted_27 _ _
noncomputable def v37_0 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-22527 / 200000 : ℝ) + (w 1) * (4213 / 62500 : ℝ) + (w 2) * (5047 / 500000 : ℝ) + (w 3) * (44533 / 1000000 : ℝ) + (w 4) * (-16459 / 1000000 : ℝ) + (w 5) * (5393 / 1000000 : ℝ) + (w 6) * (-863 / 125000 : ℝ) + (w 7) * (1451 / 1000000 : ℝ)
noncomputable def v37_9 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-25911 / 1000000 : ℝ) + (w 1) * (-48017 / 200000 : ℝ) + (w 2) * (58747 / 125000 : ℝ) + (w 3) * (-79573 / 200000 : ℝ) + (w 4) * (138297 / 500000 : ℝ) + (w 5) * (-97863 / 1000000 : ℝ) + (w 6) * (932 / 15625 : ℝ) + (w 7) * (-29149 / 500000 : ℝ)
noncomputable def v37_14 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-9411 / 1000000 : ℝ) + (w 1) * (26939 / 200000 : ℝ) + (w 2) * (-246317 / 1000000 : ℝ) + (w 3) * (205049 / 1000000 : ℝ) + (w 4) * (-130493 / 1000000 : ℝ) + (w 5) * (5019 / 125000 : ℝ) + (w 6) * (-45601 / 1000000 : ℝ) + (w 7) * (5313 / 1000000 : ℝ)
noncomputable def v37_16 (w : Fin 8 → ℝ) : ℝ := (w 0) * (9411 / 1000000 : ℝ) + (w 1) * (-26939 / 200000 : ℝ) + (w 2) * (246317 / 1000000 : ℝ) + (w 3) * (-205049 / 1000000 : ℝ) + (w 4) * (130493 / 1000000 : ℝ) + (w 5) * (-5019 / 125000 : ℝ) + (w 6) * (45601 / 1000000 : ℝ) + (w 7) * (-5313 / 1000000 : ℝ)
noncomputable def v37_27 (w : Fin 8 → ℝ) : ℝ := (w 0) * (22527 / 200000 : ℝ) + (w 1) * (-4213 / 62500 : ℝ) + (w 2) * (-5047 / 500000 : ℝ) + (w 3) * (-44533 / 1000000 : ℝ) + (w 4) * (16459 / 1000000 : ℝ) + (w 5) * (-5393 / 1000000 : ℝ) + (w 6) * (863 / 125000 : ℝ) + (w 7) * (-1451 / 1000000 : ℝ)
noncomputable def v37_37 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-9411 / 1000000 : ℝ) + (w 1) * (26939 / 200000 : ℝ) + (w 2) * (-246317 / 1000000 : ℝ) + (w 3) * (205049 / 1000000 : ℝ) + (w 4) * (-130493 / 1000000 : ℝ) + (w 5) * (5019 / 125000 : ℝ) + (w 6) * (-45601 / 1000000 : ℝ) + (w 7) * (5313 / 1000000 : ℝ)
noncomputable def v37_41 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-9411 / 1000000 : ℝ) + (w 1) * (26939 / 200000 : ℝ) + (w 2) * (-246317 / 1000000 : ℝ) + (w 3) * (205049 / 1000000 : ℝ) + (w 4) * (-130493 / 1000000 : ℝ) + (w 5) * (5019 / 125000 : ℝ) + (w 6) * (-45601 / 1000000 : ℝ) + (w 7) * (5313 / 1000000 : ℝ)
noncomputable def v37_42 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-25911 / 1000000 : ℝ) + (w 1) * (-48017 / 200000 : ℝ) + (w 2) * (58747 / 125000 : ℝ) + (w 3) * (-79573 / 200000 : ℝ) + (w 4) * (138297 / 500000 : ℝ) + (w 5) * (-97863 / 1000000 : ℝ) + (w 6) * (932 / 15625 : ℝ) + (w 7) * (-29149 / 500000 : ℝ)

theorem weighted_37 (w : Fin 8 → ℝ) (j : Fin 48) :
    (∑ l : Fin 8, w l • Cj l) 37 j = (if j = 0 then v37_0 w else 0) + (if j = 9 then v37_9 w else 0) + (if j = 14 then v37_14 w else 0) + (if j = 16 then v37_16 w else 0) + (if j = 27 then v37_27 w else 0) + (if j = 37 then v37_37 w else 0) + (if j = 41 then v37_41 w else 0) + (if j = 42 then v37_42 w else 0) := by
  simp only [Matrix.sum_apply]
  simp only [sum8, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Cj_0_dense_37, Cj_1_dense_37, Cj_2_dense_37, Cj_3_dense_37, Cj_4_dense_37, Cj_5_dense_37, Cj_6_dense_37, Cj_7_dense_37]
  simp only [v37_0, v37_9, v37_14, v37_16, v37_27, v37_37, v37_41, v37_42, indicator_add, mul_add, mul_ite, mul_zero]
  ring

theorem A_row_37 (z : ℝ) (j : Fin 48) : A48 z 37 j = (if j = 0 then v37_0 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 9 then v37_9 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 14 then v37_14 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 16 then v37_16 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 27 then v37_27 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 37 then v37_37 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 41 then v37_41 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 42 then v37_42 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) := weighted_37 _ _
noncomputable def v41_0 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-22527 / 200000 : ℝ) + (w 1) * (4213 / 62500 : ℝ) + (w 2) * (5047 / 500000 : ℝ) + (w 3) * (44533 / 1000000 : ℝ) + (w 4) * (-16459 / 1000000 : ℝ) + (w 5) * (5393 / 1000000 : ℝ) + (w 6) * (-863 / 125000 : ℝ) + (w 7) * (1451 / 1000000 : ℝ)
noncomputable def v41_9 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-25911 / 1000000 : ℝ) + (w 1) * (-48017 / 200000 : ℝ) + (w 2) * (58747 / 125000 : ℝ) + (w 3) * (-79573 / 200000 : ℝ) + (w 4) * (138297 / 500000 : ℝ) + (w 5) * (-97863 / 1000000 : ℝ) + (w 6) * (932 / 15625 : ℝ) + (w 7) * (-29149 / 500000 : ℝ)
noncomputable def v41_14 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-9411 / 1000000 : ℝ) + (w 1) * (26939 / 200000 : ℝ) + (w 2) * (-246317 / 1000000 : ℝ) + (w 3) * (205049 / 1000000 : ℝ) + (w 4) * (-130493 / 1000000 : ℝ) + (w 5) * (5019 / 125000 : ℝ) + (w 6) * (-45601 / 1000000 : ℝ) + (w 7) * (5313 / 1000000 : ℝ)
noncomputable def v41_16 (w : Fin 8 → ℝ) : ℝ := (w 0) * (9411 / 1000000 : ℝ) + (w 1) * (-26939 / 200000 : ℝ) + (w 2) * (246317 / 1000000 : ℝ) + (w 3) * (-205049 / 1000000 : ℝ) + (w 4) * (130493 / 1000000 : ℝ) + (w 5) * (-5019 / 125000 : ℝ) + (w 6) * (45601 / 1000000 : ℝ) + (w 7) * (-5313 / 1000000 : ℝ)
noncomputable def v41_27 (w : Fin 8 → ℝ) : ℝ := (w 0) * (22527 / 200000 : ℝ) + (w 1) * (-4213 / 62500 : ℝ) + (w 2) * (-5047 / 500000 : ℝ) + (w 3) * (-44533 / 1000000 : ℝ) + (w 4) * (16459 / 1000000 : ℝ) + (w 5) * (-5393 / 1000000 : ℝ) + (w 6) * (863 / 125000 : ℝ) + (w 7) * (-1451 / 1000000 : ℝ)
noncomputable def v41_37 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-9411 / 1000000 : ℝ) + (w 1) * (26939 / 200000 : ℝ) + (w 2) * (-246317 / 1000000 : ℝ) + (w 3) * (205049 / 1000000 : ℝ) + (w 4) * (-130493 / 1000000 : ℝ) + (w 5) * (5019 / 125000 : ℝ) + (w 6) * (-45601 / 1000000 : ℝ) + (w 7) * (5313 / 1000000 : ℝ)
noncomputable def v41_41 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-9411 / 1000000 : ℝ) + (w 1) * (26939 / 200000 : ℝ) + (w 2) * (-246317 / 1000000 : ℝ) + (w 3) * (205049 / 1000000 : ℝ) + (w 4) * (-130493 / 1000000 : ℝ) + (w 5) * (5019 / 125000 : ℝ) + (w 6) * (-45601 / 1000000 : ℝ) + (w 7) * (5313 / 1000000 : ℝ)
noncomputable def v41_42 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-25911 / 1000000 : ℝ) + (w 1) * (-48017 / 200000 : ℝ) + (w 2) * (58747 / 125000 : ℝ) + (w 3) * (-79573 / 200000 : ℝ) + (w 4) * (138297 / 500000 : ℝ) + (w 5) * (-97863 / 1000000 : ℝ) + (w 6) * (932 / 15625 : ℝ) + (w 7) * (-29149 / 500000 : ℝ)

theorem weighted_41 (w : Fin 8 → ℝ) (j : Fin 48) :
    (∑ l : Fin 8, w l • Cj l) 41 j = (if j = 0 then v41_0 w else 0) + (if j = 9 then v41_9 w else 0) + (if j = 14 then v41_14 w else 0) + (if j = 16 then v41_16 w else 0) + (if j = 27 then v41_27 w else 0) + (if j = 37 then v41_37 w else 0) + (if j = 41 then v41_41 w else 0) + (if j = 42 then v41_42 w else 0) := by
  simp only [Matrix.sum_apply]
  simp only [sum8, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Cj_0_dense_41, Cj_1_dense_41, Cj_2_dense_41, Cj_3_dense_41, Cj_4_dense_41, Cj_5_dense_41, Cj_6_dense_41, Cj_7_dense_41]
  simp only [v41_0, v41_9, v41_14, v41_16, v41_27, v41_37, v41_41, v41_42, indicator_add, mul_add, mul_ite, mul_zero]
  ring

theorem A_row_41 (z : ℝ) (j : Fin 48) : A48 z 41 j = (if j = 0 then v41_0 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 9 then v41_9 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 14 then v41_14 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 16 then v41_16 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 27 then v41_27 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 37 then v41_37 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 41 then v41_41 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 42 then v41_42 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) := weighted_41 _ _
noncomputable def v42_0 (w : Fin 8 → ℝ) : ℝ := (w 0) * (27071 / 250000 : ℝ) + (w 1) * (-214281 / 1000000 : ℝ) + (w 2) * (-33713 / 1000000 : ℝ) + (w 3) * (-59857 / 1000000 : ℝ) + (w 4) * (72843 / 1000000 : ℝ) + (w 5) * (2577 / 100000 : ℝ) + (w 6) * (48439 / 1000000 : ℝ) + (w 7) * (30411 / 1000000 : ℝ)
noncomputable def v42_9 (w : Fin 8 → ℝ) : ℝ := (w 0) * (134731 / 500000 : ℝ) + (w 1) * (486087 / 1000000 : ℝ) + (w 2) * (-431311 / 500000 : ℝ) + (w 3) * (792249 / 1000000 : ℝ) + (w 4) * (-112287 / 200000 : ℝ) + (w 5) * (1419 / 6250 : ℝ) + (w 6) * (-11751 / 100000 : ℝ) + (w 7) * (18111 / 250000 : ℝ)
noncomputable def v42_14 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-25911 / 1000000 : ℝ) + (w 1) * (-48017 / 200000 : ℝ) + (w 2) * (58747 / 125000 : ℝ) + (w 3) * (-79573 / 200000 : ℝ) + (w 4) * (138297 / 500000 : ℝ) + (w 5) * (-97863 / 1000000 : ℝ) + (w 6) * (932 / 15625 : ℝ) + (w 7) * (-29149 / 500000 : ℝ)
noncomputable def v42_16 (w : Fin 8 → ℝ) : ℝ := (w 0) * (25911 / 1000000 : ℝ) + (w 1) * (48017 / 200000 : ℝ) + (w 2) * (-58747 / 125000 : ℝ) + (w 3) * (79573 / 200000 : ℝ) + (w 4) * (-138297 / 500000 : ℝ) + (w 5) * (97863 / 1000000 : ℝ) + (w 6) * (-932 / 15625 : ℝ) + (w 7) * (29149 / 500000 : ℝ)
noncomputable def v42_27 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-27071 / 250000 : ℝ) + (w 1) * (214281 / 1000000 : ℝ) + (w 2) * (33713 / 1000000 : ℝ) + (w 3) * (59857 / 1000000 : ℝ) + (w 4) * (-72843 / 1000000 : ℝ) + (w 5) * (-2577 / 100000 : ℝ) + (w 6) * (-48439 / 1000000 : ℝ) + (w 7) * (-30411 / 1000000 : ℝ)
noncomputable def v42_37 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-25911 / 1000000 : ℝ) + (w 1) * (-48017 / 200000 : ℝ) + (w 2) * (58747 / 125000 : ℝ) + (w 3) * (-79573 / 200000 : ℝ) + (w 4) * (138297 / 500000 : ℝ) + (w 5) * (-97863 / 1000000 : ℝ) + (w 6) * (932 / 15625 : ℝ) + (w 7) * (-29149 / 500000 : ℝ)
noncomputable def v42_41 (w : Fin 8 → ℝ) : ℝ := (w 0) * (-25911 / 1000000 : ℝ) + (w 1) * (-48017 / 200000 : ℝ) + (w 2) * (58747 / 125000 : ℝ) + (w 3) * (-79573 / 200000 : ℝ) + (w 4) * (138297 / 500000 : ℝ) + (w 5) * (-97863 / 1000000 : ℝ) + (w 6) * (932 / 15625 : ℝ) + (w 7) * (-29149 / 500000 : ℝ)
noncomputable def v42_42 (w : Fin 8 → ℝ) : ℝ := (w 0) * (134731 / 500000 : ℝ) + (w 1) * (486087 / 1000000 : ℝ) + (w 2) * (-431311 / 500000 : ℝ) + (w 3) * (792249 / 1000000 : ℝ) + (w 4) * (-112287 / 200000 : ℝ) + (w 5) * (1419 / 6250 : ℝ) + (w 6) * (-11751 / 100000 : ℝ) + (w 7) * (18111 / 250000 : ℝ)

theorem weighted_42 (w : Fin 8 → ℝ) (j : Fin 48) :
    (∑ l : Fin 8, w l • Cj l) 42 j = (if j = 0 then v42_0 w else 0) + (if j = 9 then v42_9 w else 0) + (if j = 14 then v42_14 w else 0) + (if j = 16 then v42_16 w else 0) + (if j = 27 then v42_27 w else 0) + (if j = 37 then v42_37 w else 0) + (if j = 41 then v42_41 w else 0) + (if j = 42 then v42_42 w else 0) := by
  simp only [Matrix.sum_apply]
  simp only [sum8, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Cj_0_dense_42, Cj_1_dense_42, Cj_2_dense_42, Cj_3_dense_42, Cj_4_dense_42, Cj_5_dense_42, Cj_6_dense_42, Cj_7_dense_42]
  simp only [v42_0, v42_9, v42_14, v42_16, v42_27, v42_37, v42_41, v42_42, indicator_add, mul_add, mul_ite, mul_zero]
  ring

theorem A_row_42 (z : ℝ) (j : Fin 48) : A48 z 42 j = (if j = 0 then v42_0 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 9 then v42_9 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 14 then v42_14 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 16 then v42_16 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 27 then v42_27 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 37 then v42_37 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 41 then v42_41 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) + (if j = 42 then v42_42 (fun l => e z ^ l.val * d z ^ (7-l.val)) else 0) := weighted_42 _ _

theorem B_row_9 (z : ℝ) (j : Fin 48) : B48 z 9 j = (if j = 0 then v9_0 (fun l => 2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) else 0) + (if j = 9 then v9_9 (fun l => 2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) else 0) + (if j = 14 then v9_14 (fun l => 2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) else 0) + (if j = 16 then v9_16 (fun l => 2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) else 0) + (if j = 27 then v9_27 (fun l => 2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) else 0) + (if j = 37 then v9_37 (fun l => 2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) else 0) + (if j = 41 then v9_41 (fun l => 2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) else 0) + (if j = 42 then v9_42 (fun l => 2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) else 0) := weighted_9 _ _

noncomputable def Pclear (z : ℝ) : Mat48 :=
    let α : ℝ := 556 / 557;
    let δ : ℝ := 1 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let rho := CPhysUnit557Rows08_09Clearing272.rho;
    let d : ℝ := 1 + z ^ 2;
    let b : ℝ := 1 - z ^ 2;
    let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
    let e : ℝ := 4 * z - d;
    let Pclear : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      (9 * d ^ 20) • rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) b)) +
      (4 * α * z ^ 2 * k ^ 2 * d ^ 18) •
        (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM + (2 : ℝ) • Λ + 1) +
      ((α / 4 - δ) * k ^ 2 * d ^ 20) • 1 +
      (48 * z ^ 2 * k * d ^ 20) •
        rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) -
      (144 * z ^ 2 * b ^ 2 * d ^ 20) •
        rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) +
      (4 * z ^ 2 * k ^ 2 * d ^ 9 * (2 * d ^ 2 - 16 * z ^ 2)) • (A48 z) +
      (8 * z ^ 3 * b ^ 2 * k ^ 2 * d ^ 8) • (B48 z) -
      (16 * z ^ 4 * k ^ 2 * d ^ 9) • (Λ * (A48 z) + (A48 z) * Λ) -
      (16 * z ^ 4 * b ^ 2 * k ^ 2 / α) • ((A48 z) * (A48 z));
    Pclear

theorem LA_row (z : ℝ) (j : Fin 48) : (Λ * A48 z) 9 j = A48 z 9 j - A48 z 42 j := by
  simp only [Matrix.mul_apply, lambda_row_9, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem AL_row (z : ℝ) (j : Fin 48) : (A48 z * (Λ)) 9 j = v9_0 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (Λ) 0 j + v9_9 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (Λ) 9 j + v9_14 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (Λ) 14 j + v9_16 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (Λ) 16 j + v9_27 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (Λ) 27 j + v9_37 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (Λ) 37 j + v9_41 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (Λ) 41 j + v9_42 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (Λ) 42 j := by
  simp only [Matrix.mul_apply, A_row_9, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem AA_row (z : ℝ) (j : Fin 48) : (A48 z * (A48 z)) 9 j = v9_0 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (A48 z) 0 j + v9_9 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (A48 z) 9 j + v9_14 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (A48 z) 14 j + v9_16 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (A48 z) 16 j + v9_27 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (A48 z) 27 j + v9_37 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (A48 z) 37 j + v9_41 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (A48 z) 41 j + v9_42 (fun l : Fin 8 => e z ^ l.val * d z ^ (7-l.val)) * (A48 z) 42 j := by
  simp only [Matrix.mul_apply, A_row_9, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Dense09WeightsBa4ea8

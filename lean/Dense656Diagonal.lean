import Dense656Mode
import Dense656Physical
import Dense656Q
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace MW43Dense18Data656
theorem sum8_656 (f : Fin 8 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + 0)))))))) = _
  ring

set_option maxRecDepth 2048 in
theorem sum48_656 (f : Fin 48 → ℝ) : (∑ i, f i) = (f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + (f 24 + (f 25 + (f 26 + (f 27 + (f 28 + (f 29 + (f 30 + (f 31 + (f 32 + (f 33 + (f 34 + (f 35 + (f 36 + (f 37 + (f 38 + (f 39 + (f 40 + (f 41 + (f 42 + (f 43 + (f 44 + (f 45 + (f 46 + (f 47 + 0)))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + (f 24 + (f 25 + (f 26 + (f 27 + (f 28 + (f 29 + (f 30 + (f 31 + (f 32 + (f 33 + (f 34 + (f 35 + (f 36 + (f 37 + (f 38 + (f 39 + (f 40 + (f 41 + (f 42 + (f 43 + (f 44 + (f 45 + (f 46 + (f 47 + 0)))))))))))))))))))))))))))))))))))))))))))))))) = (f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + (f 24 + (f 25 + (f 26 + (f 27 + (f 28 + (f 29 + (f 30 + (f 31 + (f 32 + (f 33 + (f 34 + (f 35 + (f 36 + (f 37 + (f 38 + (f 39 + (f 40 + (f 41 + (f 42 + (f 43 + (f 44 + (f 45 + (f 46 + (f 47 + 0))))))))))))))))))))))))))))))))))))))))))))))))
  rfl

theorem idx_value656_0 : idx 0 = [0, 9, 14, 16, 27, 37, 41, 42] := rfl
theorem idx_value656_1 : idx 1 = [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := rfl
theorem idx_value656_2 : idx 2 = [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := rfl
theorem idx_value656_3 : idx 3 = [3, 13, 17, 18, 24, 33, 38, 40] := rfl
theorem idx_value656_4 : idx 4 = [6, 45] := rfl
theorem idx_value656_5 : idx 5 = [7, 23, 32, 46] := rfl
theorem idx_value656_6 : idx 6 = [8, 22, 31, 47] := rfl
theorem idx_value656_7 : idx 7 = [21, 30] := rfl

theorem cj_lookup656_18_3 (l : Fin 8) : Cj l 18 3 =
    ((((((raw 3).getD l.val []).getD 3 []).getD 0 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_18_3 (l : Fin 8) : Cj l 18 3 =
    ((![(-27071/250000 : ℚ), (214281/1000000 : ℚ), (33713/1000000 : ℚ), (59857/1000000 : ℚ), (-72843/1000000 : ℚ), (-2577/100000 : ℚ), (-48439/1000000 : ℚ), (-30411/1000000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_18_3]
  fin_cases l <;> rfl

theorem cj_lookup656_18_13 (l : Fin 8) : Cj l 18 13 =
    ((((((raw 3).getD l.val []).getD 3 []).getD 1 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_18_13 (l : Fin 8) : Cj l 18 13 =
    ((![(-25911/1000000 : ℚ), (-48017/200000 : ℚ), (58747/125000 : ℚ), (-79573/200000 : ℚ), (138297/500000 : ℚ), (-97863/1000000 : ℚ), (932/15625 : ℚ), (-29149/500000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_18_13]
  fin_cases l <;> rfl

theorem cj_lookup656_18_17 (l : Fin 8) : Cj l 18 17 =
    ((((((raw 3).getD l.val []).getD 3 []).getD 2 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_18_17 (l : Fin 8) : Cj l 18 17 =
    ((![(-25911/1000000 : ℚ), (-48017/200000 : ℚ), (58747/125000 : ℚ), (-79573/200000 : ℚ), (138297/500000 : ℚ), (-97863/1000000 : ℚ), (932/15625 : ℚ), (-29149/500000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_18_17]
  fin_cases l <;> rfl

theorem cj_lookup656_18_18 (l : Fin 8) : Cj l 18 18 =
    ((((((raw 3).getD l.val []).getD 3 []).getD 3 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_18_18 (l : Fin 8) : Cj l 18 18 =
    ((![(134731/500000 : ℚ), (486087/1000000 : ℚ), (-431311/500000 : ℚ), (792249/1000000 : ℚ), (-112287/200000 : ℚ), (1419/6250 : ℚ), (-11751/100000 : ℚ), (18111/250000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_18_18]
  fin_cases l <;> rfl

theorem cj_lookup656_18_24 (l : Fin 8) : Cj l 18 24 =
    ((((((raw 3).getD l.val []).getD 3 []).getD 4 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_18_24 (l : Fin 8) : Cj l 18 24 =
    ((![(-27071/250000 : ℚ), (214281/1000000 : ℚ), (33713/1000000 : ℚ), (59857/1000000 : ℚ), (-72843/1000000 : ℚ), (-2577/100000 : ℚ), (-48439/1000000 : ℚ), (-30411/1000000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_18_24]
  fin_cases l <;> rfl

theorem cj_lookup656_18_33 (l : Fin 8) : Cj l 18 33 =
    ((((((raw 3).getD l.val []).getD 3 []).getD 5 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_18_33 (l : Fin 8) : Cj l 18 33 =
    ((![(-134731/500000 : ℚ), (-486087/1000000 : ℚ), (431311/500000 : ℚ), (-792249/1000000 : ℚ), (112287/200000 : ℚ), (-1419/6250 : ℚ), (11751/100000 : ℚ), (-18111/250000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_18_33]
  fin_cases l <;> rfl

theorem cj_lookup656_18_38 (l : Fin 8) : Cj l 18 38 =
    ((((((raw 3).getD l.val []).getD 3 []).getD 6 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_18_38 (l : Fin 8) : Cj l 18 38 =
    ((![(25911/1000000 : ℚ), (48017/200000 : ℚ), (-58747/125000 : ℚ), (79573/200000 : ℚ), (-138297/500000 : ℚ), (97863/1000000 : ℚ), (-932/15625 : ℚ), (29149/500000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_18_38]
  fin_cases l <;> rfl

theorem cj_lookup656_18_40 (l : Fin 8) : Cj l 18 40 =
    ((((((raw 3).getD l.val []).getD 3 []).getD 7 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_18_40 (l : Fin 8) : Cj l 18 40 =
    ((![(-25911/1000000 : ℚ), (-48017/200000 : ℚ), (58747/125000 : ℚ), (-79573/200000 : ℚ), (138297/500000 : ℚ), (-97863/1000000 : ℚ), (932/15625 : ℚ), (-29149/500000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_18_40]
  fin_cases l <;> rfl

theorem cj_lookup656_3_18 (l : Fin 8) : Cj l 3 18 =
    ((((((raw 3).getD l.val []).getD 0 []).getD 3 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_3_18 (l : Fin 8) : Cj l 3 18 =
    ((![(-27071/250000 : ℚ), (214281/1000000 : ℚ), (33713/1000000 : ℚ), (59857/1000000 : ℚ), (-72843/1000000 : ℚ), (-2577/100000 : ℚ), (-48439/1000000 : ℚ), (-30411/1000000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_3_18]
  fin_cases l <;> rfl

theorem cj_lookup656_13_18 (l : Fin 8) : Cj l 13 18 =
    ((((((raw 3).getD l.val []).getD 1 []).getD 3 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_13_18 (l : Fin 8) : Cj l 13 18 =
    ((![(-25911/1000000 : ℚ), (-48017/200000 : ℚ), (58747/125000 : ℚ), (-79573/200000 : ℚ), (138297/500000 : ℚ), (-97863/1000000 : ℚ), (932/15625 : ℚ), (-29149/500000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_13_18]
  fin_cases l <;> rfl

theorem cj_lookup656_17_18 (l : Fin 8) : Cj l 17 18 =
    ((((((raw 3).getD l.val []).getD 2 []).getD 3 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_17_18 (l : Fin 8) : Cj l 17 18 =
    ((![(-25911/1000000 : ℚ), (-48017/200000 : ℚ), (58747/125000 : ℚ), (-79573/200000 : ℚ), (138297/500000 : ℚ), (-97863/1000000 : ℚ), (932/15625 : ℚ), (-29149/500000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_17_18]
  fin_cases l <;> rfl

theorem cj_lookup656_24_18 (l : Fin 8) : Cj l 24 18 =
    ((((((raw 3).getD l.val []).getD 4 []).getD 3 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_24_18 (l : Fin 8) : Cj l 24 18 =
    ((![(-27071/250000 : ℚ), (214281/1000000 : ℚ), (33713/1000000 : ℚ), (59857/1000000 : ℚ), (-72843/1000000 : ℚ), (-2577/100000 : ℚ), (-48439/1000000 : ℚ), (-30411/1000000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_24_18]
  fin_cases l <;> rfl

theorem cj_lookup656_33_18 (l : Fin 8) : Cj l 33 18 =
    ((((((raw 3).getD l.val []).getD 5 []).getD 3 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_33_18 (l : Fin 8) : Cj l 33 18 =
    ((![(-134731/500000 : ℚ), (-486087/1000000 : ℚ), (431311/500000 : ℚ), (-792249/1000000 : ℚ), (112287/200000 : ℚ), (-1419/6250 : ℚ), (11751/100000 : ℚ), (-18111/250000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_33_18]
  fin_cases l <;> rfl

theorem cj_lookup656_38_18 (l : Fin 8) : Cj l 38 18 =
    ((((((raw 3).getD l.val []).getD 6 []).getD 3 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_38_18 (l : Fin 8) : Cj l 38 18 =
    ((![(25911/1000000 : ℚ), (48017/200000 : ℚ), (-58747/125000 : ℚ), (79573/200000 : ℚ), (-138297/500000 : ℚ), (97863/1000000 : ℚ), (-932/15625 : ℚ), (29149/500000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_38_18]
  fin_cases l <;> rfl

theorem cj_lookup656_40_18 (l : Fin 8) : Cj l 40 18 =
    ((((((raw 3).getD l.val []).getD 7 []).getD 3 0) : ℚ) : ℝ) := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem cj_coeff656_40_18 (l : Fin 8) : Cj l 40 18 =
    ((![(-25911/1000000 : ℚ), (-48017/200000 : ℚ), (58747/125000 : ℚ), (-79573/200000 : ℚ), (138297/500000 : ℚ), (-97863/1000000 : ℚ), (932/15625 : ℚ), (-29149/500000 : ℚ)] l : ℚ) : ℝ) := by
  rw [cj_lookup656_40_18]
  fin_cases l <;> rfl

open CPhysUnit557Rows18_19Clearing272
set_option maxHeartbeats 400000 in
theorem a_18_3 (z : ℝ) : A48 z 18 3 = (-27071 / 250000 : ℝ) * e z ^ 0 * d z ^ 7 + (214281 / 1000000 : ℝ) * e z ^ 1 * d z ^ 6 + (33713 / 1000000 : ℝ) * e z ^ 2 * d z ^ 5 + (59857 / 1000000 : ℝ) * e z ^ 3 * d z ^ 4 + (-72843 / 1000000 : ℝ) * e z ^ 4 * d z ^ 3 + (-2577 / 100000 : ℝ) * e z ^ 5 * d z ^ 2 + (-48439 / 1000000 : ℝ) * e z ^ 6 * d z ^ 1 + (-30411 / 1000000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 18 3 = ((-27071/250000) : ℝ) := by
    rw [cj_lookup656_18_3]
    change (((-27071/250000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 18 3 = ((214281/1000000) : ℝ) := by
    rw [cj_lookup656_18_3]
    change (((214281/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 18 3 = ((33713/1000000) : ℝ) := by
    rw [cj_lookup656_18_3]
    change (((33713/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 18 3 = ((59857/1000000) : ℝ) := by
    rw [cj_lookup656_18_3]
    change (((59857/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 18 3 = ((-72843/1000000) : ℝ) := by
    rw [cj_lookup656_18_3]
    change (((-72843/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 18 3 = ((-2577/100000) : ℝ) := by
    rw [cj_lookup656_18_3]
    change (((-2577/100000) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 18 3 = ((-48439/1000000) : ℝ) := by
    rw [cj_lookup656_18_3]
    change (((-48439/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 18 3 = ((-30411/1000000) : ℝ) := by
    rw [cj_lookup656_18_3]
    change (((-30411/1000000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem a_18_13 (z : ℝ) : A48 z 18 13 = (-25911 / 1000000 : ℝ) * e z ^ 0 * d z ^ 7 + (-48017 / 200000 : ℝ) * e z ^ 1 * d z ^ 6 + (58747 / 125000 : ℝ) * e z ^ 2 * d z ^ 5 + (-79573 / 200000 : ℝ) * e z ^ 3 * d z ^ 4 + (138297 / 500000 : ℝ) * e z ^ 4 * d z ^ 3 + (-97863 / 1000000 : ℝ) * e z ^ 5 * d z ^ 2 + (932 / 15625 : ℝ) * e z ^ 6 * d z ^ 1 + (-29149 / 500000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 18 13 = ((-25911/1000000) : ℝ) := by
    rw [cj_lookup656_18_13]
    change (((-25911/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 18 13 = ((-48017/200000) : ℝ) := by
    rw [cj_lookup656_18_13]
    change (((-48017/200000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 18 13 = ((58747/125000) : ℝ) := by
    rw [cj_lookup656_18_13]
    change (((58747/125000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 18 13 = ((-79573/200000) : ℝ) := by
    rw [cj_lookup656_18_13]
    change (((-79573/200000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 18 13 = ((138297/500000) : ℝ) := by
    rw [cj_lookup656_18_13]
    change (((138297/500000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 18 13 = ((-97863/1000000) : ℝ) := by
    rw [cj_lookup656_18_13]
    change (((-97863/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 18 13 = ((932/15625) : ℝ) := by
    rw [cj_lookup656_18_13]
    change (((932/15625) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 18 13 = ((-29149/500000) : ℝ) := by
    rw [cj_lookup656_18_13]
    change (((-29149/500000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem a_18_17 (z : ℝ) : A48 z 18 17 = (-25911 / 1000000 : ℝ) * e z ^ 0 * d z ^ 7 + (-48017 / 200000 : ℝ) * e z ^ 1 * d z ^ 6 + (58747 / 125000 : ℝ) * e z ^ 2 * d z ^ 5 + (-79573 / 200000 : ℝ) * e z ^ 3 * d z ^ 4 + (138297 / 500000 : ℝ) * e z ^ 4 * d z ^ 3 + (-97863 / 1000000 : ℝ) * e z ^ 5 * d z ^ 2 + (932 / 15625 : ℝ) * e z ^ 6 * d z ^ 1 + (-29149 / 500000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 18 17 = ((-25911/1000000) : ℝ) := by
    rw [cj_lookup656_18_17]
    change (((-25911/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 18 17 = ((-48017/200000) : ℝ) := by
    rw [cj_lookup656_18_17]
    change (((-48017/200000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 18 17 = ((58747/125000) : ℝ) := by
    rw [cj_lookup656_18_17]
    change (((58747/125000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 18 17 = ((-79573/200000) : ℝ) := by
    rw [cj_lookup656_18_17]
    change (((-79573/200000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 18 17 = ((138297/500000) : ℝ) := by
    rw [cj_lookup656_18_17]
    change (((138297/500000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 18 17 = ((-97863/1000000) : ℝ) := by
    rw [cj_lookup656_18_17]
    change (((-97863/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 18 17 = ((932/15625) : ℝ) := by
    rw [cj_lookup656_18_17]
    change (((932/15625) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 18 17 = ((-29149/500000) : ℝ) := by
    rw [cj_lookup656_18_17]
    change (((-29149/500000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem a_18_18 (z : ℝ) : A48 z 18 18 = (134731 / 500000 : ℝ) * e z ^ 0 * d z ^ 7 + (486087 / 1000000 : ℝ) * e z ^ 1 * d z ^ 6 + (-431311 / 500000 : ℝ) * e z ^ 2 * d z ^ 5 + (792249 / 1000000 : ℝ) * e z ^ 3 * d z ^ 4 + (-112287 / 200000 : ℝ) * e z ^ 4 * d z ^ 3 + (1419 / 6250 : ℝ) * e z ^ 5 * d z ^ 2 + (-11751 / 100000 : ℝ) * e z ^ 6 * d z ^ 1 + (18111 / 250000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 18 18 = ((134731/500000) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((134731/500000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 18 18 = ((486087/1000000) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((486087/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 18 18 = ((-431311/500000) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((-431311/500000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 18 18 = ((792249/1000000) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((792249/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 18 18 = ((-112287/200000) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((-112287/200000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 18 18 = ((1419/6250) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((1419/6250) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 18 18 = ((-11751/100000) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((-11751/100000) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 18 18 = ((18111/250000) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((18111/250000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem a_18_24 (z : ℝ) : A48 z 18 24 = (-27071 / 250000 : ℝ) * e z ^ 0 * d z ^ 7 + (214281 / 1000000 : ℝ) * e z ^ 1 * d z ^ 6 + (33713 / 1000000 : ℝ) * e z ^ 2 * d z ^ 5 + (59857 / 1000000 : ℝ) * e z ^ 3 * d z ^ 4 + (-72843 / 1000000 : ℝ) * e z ^ 4 * d z ^ 3 + (-2577 / 100000 : ℝ) * e z ^ 5 * d z ^ 2 + (-48439 / 1000000 : ℝ) * e z ^ 6 * d z ^ 1 + (-30411 / 1000000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 18 24 = ((-27071/250000) : ℝ) := by
    rw [cj_lookup656_18_24]
    change (((-27071/250000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 18 24 = ((214281/1000000) : ℝ) := by
    rw [cj_lookup656_18_24]
    change (((214281/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 18 24 = ((33713/1000000) : ℝ) := by
    rw [cj_lookup656_18_24]
    change (((33713/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 18 24 = ((59857/1000000) : ℝ) := by
    rw [cj_lookup656_18_24]
    change (((59857/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 18 24 = ((-72843/1000000) : ℝ) := by
    rw [cj_lookup656_18_24]
    change (((-72843/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 18 24 = ((-2577/100000) : ℝ) := by
    rw [cj_lookup656_18_24]
    change (((-2577/100000) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 18 24 = ((-48439/1000000) : ℝ) := by
    rw [cj_lookup656_18_24]
    change (((-48439/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 18 24 = ((-30411/1000000) : ℝ) := by
    rw [cj_lookup656_18_24]
    change (((-30411/1000000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem a_18_33 (z : ℝ) : A48 z 18 33 = (-134731 / 500000 : ℝ) * e z ^ 0 * d z ^ 7 + (-486087 / 1000000 : ℝ) * e z ^ 1 * d z ^ 6 + (431311 / 500000 : ℝ) * e z ^ 2 * d z ^ 5 + (-792249 / 1000000 : ℝ) * e z ^ 3 * d z ^ 4 + (112287 / 200000 : ℝ) * e z ^ 4 * d z ^ 3 + (-1419 / 6250 : ℝ) * e z ^ 5 * d z ^ 2 + (11751 / 100000 : ℝ) * e z ^ 6 * d z ^ 1 + (-18111 / 250000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 18 33 = ((-134731/500000) : ℝ) := by
    rw [cj_lookup656_18_33]
    change (((-134731/500000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 18 33 = ((-486087/1000000) : ℝ) := by
    rw [cj_lookup656_18_33]
    change (((-486087/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 18 33 = ((431311/500000) : ℝ) := by
    rw [cj_lookup656_18_33]
    change (((431311/500000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 18 33 = ((-792249/1000000) : ℝ) := by
    rw [cj_lookup656_18_33]
    change (((-792249/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 18 33 = ((112287/200000) : ℝ) := by
    rw [cj_lookup656_18_33]
    change (((112287/200000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 18 33 = ((-1419/6250) : ℝ) := by
    rw [cj_lookup656_18_33]
    change (((-1419/6250) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 18 33 = ((11751/100000) : ℝ) := by
    rw [cj_lookup656_18_33]
    change (((11751/100000) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 18 33 = ((-18111/250000) : ℝ) := by
    rw [cj_lookup656_18_33]
    change (((-18111/250000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem a_18_38 (z : ℝ) : A48 z 18 38 = (25911 / 1000000 : ℝ) * e z ^ 0 * d z ^ 7 + (48017 / 200000 : ℝ) * e z ^ 1 * d z ^ 6 + (-58747 / 125000 : ℝ) * e z ^ 2 * d z ^ 5 + (79573 / 200000 : ℝ) * e z ^ 3 * d z ^ 4 + (-138297 / 500000 : ℝ) * e z ^ 4 * d z ^ 3 + (97863 / 1000000 : ℝ) * e z ^ 5 * d z ^ 2 + (-932 / 15625 : ℝ) * e z ^ 6 * d z ^ 1 + (29149 / 500000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 18 38 = ((25911/1000000) : ℝ) := by
    rw [cj_lookup656_18_38]
    change (((25911/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 18 38 = ((48017/200000) : ℝ) := by
    rw [cj_lookup656_18_38]
    change (((48017/200000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 18 38 = ((-58747/125000) : ℝ) := by
    rw [cj_lookup656_18_38]
    change (((-58747/125000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 18 38 = ((79573/200000) : ℝ) := by
    rw [cj_lookup656_18_38]
    change (((79573/200000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 18 38 = ((-138297/500000) : ℝ) := by
    rw [cj_lookup656_18_38]
    change (((-138297/500000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 18 38 = ((97863/1000000) : ℝ) := by
    rw [cj_lookup656_18_38]
    change (((97863/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 18 38 = ((-932/15625) : ℝ) := by
    rw [cj_lookup656_18_38]
    change (((-932/15625) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 18 38 = ((29149/500000) : ℝ) := by
    rw [cj_lookup656_18_38]
    change (((29149/500000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem a_18_40 (z : ℝ) : A48 z 18 40 = (-25911 / 1000000 : ℝ) * e z ^ 0 * d z ^ 7 + (-48017 / 200000 : ℝ) * e z ^ 1 * d z ^ 6 + (58747 / 125000 : ℝ) * e z ^ 2 * d z ^ 5 + (-79573 / 200000 : ℝ) * e z ^ 3 * d z ^ 4 + (138297 / 500000 : ℝ) * e z ^ 4 * d z ^ 3 + (-97863 / 1000000 : ℝ) * e z ^ 5 * d z ^ 2 + (932 / 15625 : ℝ) * e z ^ 6 * d z ^ 1 + (-29149 / 500000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 18 40 = ((-25911/1000000) : ℝ) := by
    rw [cj_lookup656_18_40]
    change (((-25911/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 18 40 = ((-48017/200000) : ℝ) := by
    rw [cj_lookup656_18_40]
    change (((-48017/200000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 18 40 = ((58747/125000) : ℝ) := by
    rw [cj_lookup656_18_40]
    change (((58747/125000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 18 40 = ((-79573/200000) : ℝ) := by
    rw [cj_lookup656_18_40]
    change (((-79573/200000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 18 40 = ((138297/500000) : ℝ) := by
    rw [cj_lookup656_18_40]
    change (((138297/500000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 18 40 = ((-97863/1000000) : ℝ) := by
    rw [cj_lookup656_18_40]
    change (((-97863/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 18 40 = ((932/15625) : ℝ) := by
    rw [cj_lookup656_18_40]
    change (((932/15625) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 18 40 = ((-29149/500000) : ℝ) := by
    rw [cj_lookup656_18_40]
    change (((-29149/500000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem a_3_18 (z : ℝ) : A48 z 3 18 = (-27071 / 250000 : ℝ) * e z ^ 0 * d z ^ 7 + (214281 / 1000000 : ℝ) * e z ^ 1 * d z ^ 6 + (33713 / 1000000 : ℝ) * e z ^ 2 * d z ^ 5 + (59857 / 1000000 : ℝ) * e z ^ 3 * d z ^ 4 + (-72843 / 1000000 : ℝ) * e z ^ 4 * d z ^ 3 + (-2577 / 100000 : ℝ) * e z ^ 5 * d z ^ 2 + (-48439 / 1000000 : ℝ) * e z ^ 6 * d z ^ 1 + (-30411 / 1000000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 3 18 = ((-27071/250000) : ℝ) := by
    rw [cj_lookup656_3_18]
    change (((-27071/250000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 3 18 = ((214281/1000000) : ℝ) := by
    rw [cj_lookup656_3_18]
    change (((214281/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 3 18 = ((33713/1000000) : ℝ) := by
    rw [cj_lookup656_3_18]
    change (((33713/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 3 18 = ((59857/1000000) : ℝ) := by
    rw [cj_lookup656_3_18]
    change (((59857/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 3 18 = ((-72843/1000000) : ℝ) := by
    rw [cj_lookup656_3_18]
    change (((-72843/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 3 18 = ((-2577/100000) : ℝ) := by
    rw [cj_lookup656_3_18]
    change (((-2577/100000) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 3 18 = ((-48439/1000000) : ℝ) := by
    rw [cj_lookup656_3_18]
    change (((-48439/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 3 18 = ((-30411/1000000) : ℝ) := by
    rw [cj_lookup656_3_18]
    change (((-30411/1000000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem a_13_18 (z : ℝ) : A48 z 13 18 = (-25911 / 1000000 : ℝ) * e z ^ 0 * d z ^ 7 + (-48017 / 200000 : ℝ) * e z ^ 1 * d z ^ 6 + (58747 / 125000 : ℝ) * e z ^ 2 * d z ^ 5 + (-79573 / 200000 : ℝ) * e z ^ 3 * d z ^ 4 + (138297 / 500000 : ℝ) * e z ^ 4 * d z ^ 3 + (-97863 / 1000000 : ℝ) * e z ^ 5 * d z ^ 2 + (932 / 15625 : ℝ) * e z ^ 6 * d z ^ 1 + (-29149 / 500000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 13 18 = ((-25911/1000000) : ℝ) := by
    rw [cj_lookup656_13_18]
    change (((-25911/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 13 18 = ((-48017/200000) : ℝ) := by
    rw [cj_lookup656_13_18]
    change (((-48017/200000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 13 18 = ((58747/125000) : ℝ) := by
    rw [cj_lookup656_13_18]
    change (((58747/125000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 13 18 = ((-79573/200000) : ℝ) := by
    rw [cj_lookup656_13_18]
    change (((-79573/200000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 13 18 = ((138297/500000) : ℝ) := by
    rw [cj_lookup656_13_18]
    change (((138297/500000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 13 18 = ((-97863/1000000) : ℝ) := by
    rw [cj_lookup656_13_18]
    change (((-97863/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 13 18 = ((932/15625) : ℝ) := by
    rw [cj_lookup656_13_18]
    change (((932/15625) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 13 18 = ((-29149/500000) : ℝ) := by
    rw [cj_lookup656_13_18]
    change (((-29149/500000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem a_17_18 (z : ℝ) : A48 z 17 18 = (-25911 / 1000000 : ℝ) * e z ^ 0 * d z ^ 7 + (-48017 / 200000 : ℝ) * e z ^ 1 * d z ^ 6 + (58747 / 125000 : ℝ) * e z ^ 2 * d z ^ 5 + (-79573 / 200000 : ℝ) * e z ^ 3 * d z ^ 4 + (138297 / 500000 : ℝ) * e z ^ 4 * d z ^ 3 + (-97863 / 1000000 : ℝ) * e z ^ 5 * d z ^ 2 + (932 / 15625 : ℝ) * e z ^ 6 * d z ^ 1 + (-29149 / 500000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 17 18 = ((-25911/1000000) : ℝ) := by
    rw [cj_lookup656_17_18]
    change (((-25911/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 17 18 = ((-48017/200000) : ℝ) := by
    rw [cj_lookup656_17_18]
    change (((-48017/200000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 17 18 = ((58747/125000) : ℝ) := by
    rw [cj_lookup656_17_18]
    change (((58747/125000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 17 18 = ((-79573/200000) : ℝ) := by
    rw [cj_lookup656_17_18]
    change (((-79573/200000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 17 18 = ((138297/500000) : ℝ) := by
    rw [cj_lookup656_17_18]
    change (((138297/500000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 17 18 = ((-97863/1000000) : ℝ) := by
    rw [cj_lookup656_17_18]
    change (((-97863/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 17 18 = ((932/15625) : ℝ) := by
    rw [cj_lookup656_17_18]
    change (((932/15625) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 17 18 = ((-29149/500000) : ℝ) := by
    rw [cj_lookup656_17_18]
    change (((-29149/500000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem a_24_18 (z : ℝ) : A48 z 24 18 = (-27071 / 250000 : ℝ) * e z ^ 0 * d z ^ 7 + (214281 / 1000000 : ℝ) * e z ^ 1 * d z ^ 6 + (33713 / 1000000 : ℝ) * e z ^ 2 * d z ^ 5 + (59857 / 1000000 : ℝ) * e z ^ 3 * d z ^ 4 + (-72843 / 1000000 : ℝ) * e z ^ 4 * d z ^ 3 + (-2577 / 100000 : ℝ) * e z ^ 5 * d z ^ 2 + (-48439 / 1000000 : ℝ) * e z ^ 6 * d z ^ 1 + (-30411 / 1000000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 24 18 = ((-27071/250000) : ℝ) := by
    rw [cj_lookup656_24_18]
    change (((-27071/250000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 24 18 = ((214281/1000000) : ℝ) := by
    rw [cj_lookup656_24_18]
    change (((214281/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 24 18 = ((33713/1000000) : ℝ) := by
    rw [cj_lookup656_24_18]
    change (((33713/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 24 18 = ((59857/1000000) : ℝ) := by
    rw [cj_lookup656_24_18]
    change (((59857/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 24 18 = ((-72843/1000000) : ℝ) := by
    rw [cj_lookup656_24_18]
    change (((-72843/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 24 18 = ((-2577/100000) : ℝ) := by
    rw [cj_lookup656_24_18]
    change (((-2577/100000) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 24 18 = ((-48439/1000000) : ℝ) := by
    rw [cj_lookup656_24_18]
    change (((-48439/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 24 18 = ((-30411/1000000) : ℝ) := by
    rw [cj_lookup656_24_18]
    change (((-30411/1000000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem a_33_18 (z : ℝ) : A48 z 33 18 = (-134731 / 500000 : ℝ) * e z ^ 0 * d z ^ 7 + (-486087 / 1000000 : ℝ) * e z ^ 1 * d z ^ 6 + (431311 / 500000 : ℝ) * e z ^ 2 * d z ^ 5 + (-792249 / 1000000 : ℝ) * e z ^ 3 * d z ^ 4 + (112287 / 200000 : ℝ) * e z ^ 4 * d z ^ 3 + (-1419 / 6250 : ℝ) * e z ^ 5 * d z ^ 2 + (11751 / 100000 : ℝ) * e z ^ 6 * d z ^ 1 + (-18111 / 250000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 33 18 = ((-134731/500000) : ℝ) := by
    rw [cj_lookup656_33_18]
    change (((-134731/500000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 33 18 = ((-486087/1000000) : ℝ) := by
    rw [cj_lookup656_33_18]
    change (((-486087/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 33 18 = ((431311/500000) : ℝ) := by
    rw [cj_lookup656_33_18]
    change (((431311/500000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 33 18 = ((-792249/1000000) : ℝ) := by
    rw [cj_lookup656_33_18]
    change (((-792249/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 33 18 = ((112287/200000) : ℝ) := by
    rw [cj_lookup656_33_18]
    change (((112287/200000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 33 18 = ((-1419/6250) : ℝ) := by
    rw [cj_lookup656_33_18]
    change (((-1419/6250) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 33 18 = ((11751/100000) : ℝ) := by
    rw [cj_lookup656_33_18]
    change (((11751/100000) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 33 18 = ((-18111/250000) : ℝ) := by
    rw [cj_lookup656_33_18]
    change (((-18111/250000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem a_38_18 (z : ℝ) : A48 z 38 18 = (25911 / 1000000 : ℝ) * e z ^ 0 * d z ^ 7 + (48017 / 200000 : ℝ) * e z ^ 1 * d z ^ 6 + (-58747 / 125000 : ℝ) * e z ^ 2 * d z ^ 5 + (79573 / 200000 : ℝ) * e z ^ 3 * d z ^ 4 + (-138297 / 500000 : ℝ) * e z ^ 4 * d z ^ 3 + (97863 / 1000000 : ℝ) * e z ^ 5 * d z ^ 2 + (-932 / 15625 : ℝ) * e z ^ 6 * d z ^ 1 + (29149 / 500000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 38 18 = ((25911/1000000) : ℝ) := by
    rw [cj_lookup656_38_18]
    change (((25911/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 38 18 = ((48017/200000) : ℝ) := by
    rw [cj_lookup656_38_18]
    change (((48017/200000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 38 18 = ((-58747/125000) : ℝ) := by
    rw [cj_lookup656_38_18]
    change (((-58747/125000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 38 18 = ((79573/200000) : ℝ) := by
    rw [cj_lookup656_38_18]
    change (((79573/200000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 38 18 = ((-138297/500000) : ℝ) := by
    rw [cj_lookup656_38_18]
    change (((-138297/500000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 38 18 = ((97863/1000000) : ℝ) := by
    rw [cj_lookup656_38_18]
    change (((97863/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 38 18 = ((-932/15625) : ℝ) := by
    rw [cj_lookup656_38_18]
    change (((-932/15625) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 38 18 = ((29149/500000) : ℝ) := by
    rw [cj_lookup656_38_18]
    change (((29149/500000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem a_40_18 (z : ℝ) : A48 z 40 18 = (-25911 / 1000000 : ℝ) * e z ^ 0 * d z ^ 7 + (-48017 / 200000 : ℝ) * e z ^ 1 * d z ^ 6 + (58747 / 125000 : ℝ) * e z ^ 2 * d z ^ 5 + (-79573 / 200000 : ℝ) * e z ^ 3 * d z ^ 4 + (138297 / 500000 : ℝ) * e z ^ 4 * d z ^ 3 + (-97863 / 1000000 : ℝ) * e z ^ 5 * d z ^ 2 + (932 / 15625 : ℝ) * e z ^ 6 * d z ^ 1 + (-29149 / 500000 : ℝ) * e z ^ 7 * d z ^ 0 := by
  have hc0 : Cj 0 40 18 = ((-25911/1000000) : ℝ) := by
    rw [cj_lookup656_40_18]
    change (((-25911/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 40 18 = ((-48017/200000) : ℝ) := by
    rw [cj_lookup656_40_18]
    change (((-48017/200000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 40 18 = ((58747/125000) : ℝ) := by
    rw [cj_lookup656_40_18]
    change (((58747/125000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 40 18 = ((-79573/200000) : ℝ) := by
    rw [cj_lookup656_40_18]
    change (((-79573/200000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 40 18 = ((138297/500000) : ℝ) := by
    rw [cj_lookup656_40_18]
    change (((138297/500000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 40 18 = ((-97863/1000000) : ℝ) := by
    rw [cj_lookup656_40_18]
    change (((-97863/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 40 18 = ((932/15625) : ℝ) := by
    rw [cj_lookup656_40_18]
    change (((932/15625) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 40 18 = ((-29149/500000) : ℝ) := by
    rw [cj_lookup656_40_18]
    change (((-29149/500000) : ℚ) : ℝ) = _
    norm_num
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

set_option maxHeartbeats 400000 in
theorem b_18_18 (z : ℝ) : B48 z 18 18 = (2 * 1 * (486087 / 1000000 : ℝ)) * e z ^ 0 * d z ^ 7 + (2 * 2 * (-431311 / 500000 : ℝ)) * e z ^ 1 * d z ^ 6 + (2 * 3 * (792249 / 1000000 : ℝ)) * e z ^ 2 * d z ^ 5 + (2 * 4 * (-112287 / 200000 : ℝ)) * e z ^ 3 * d z ^ 4 + (2 * 5 * (1419 / 6250 : ℝ)) * e z ^ 4 * d z ^ 3 + (2 * 6 * (-11751 / 100000 : ℝ)) * e z ^ 5 * d z ^ 2 + (2 * 7 * (18111 / 250000 : ℝ)) * e z ^ 6 * d z ^ 1 := by
  have hc0 : Cj 0 18 18 = ((134731/500000) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((134731/500000) : ℚ) : ℝ) = _
    norm_num
  have hc1 : Cj 1 18 18 = ((486087/1000000) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((486087/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc2 : Cj 2 18 18 = ((-431311/500000) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((-431311/500000) : ℚ) : ℝ) = _
    norm_num
  have hc3 : Cj 3 18 18 = ((792249/1000000) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((792249/1000000) : ℚ) : ℝ) = _
    norm_num
  have hc4 : Cj 4 18 18 = ((-112287/200000) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((-112287/200000) : ℚ) : ℝ) = _
    norm_num
  have hc5 : Cj 5 18 18 = ((1419/6250) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((1419/6250) : ℚ) : ℝ) = _
    norm_num
  have hc6 : Cj 6 18 18 = ((-11751/100000) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((-11751/100000) : ℚ) : ℝ) = _
    norm_num
  have hc7 : Cj 7 18 18 = ((18111/250000) : ℝ) := by
    rw [cj_lookup656_18_18]
    change (((18111/250000) : ℚ) : ℝ) = _
    norm_num
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum8_656]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num [Fin.coe_ofNat_eq_mod]
  <;> ring

open CPhysUnit557Rows18_19Clearing272
set_option maxHeartbeats 400000 in
theorem cj_outside_18 (l : Fin 8) (j : Fin 48)
    (hj : j.val ∉ idx 3) : Cj l 18 j = 0 := by
  simp only [Cj, sum8_656, idx_value656_0, idx_value656_1, idx_value656_2, idx_value656_3, idx_value656_4, idx_value656_5, idx_value656_6, idx_value656_7] at hj ⊢
  simp_all [Fin.coe_ofNat_eq_mod]
  <;> tauto

set_option maxHeartbeats 400000 in
theorem a_outside_18 (z : ℝ) (j : Fin 48)
    (hj : j.val ∉ idx 3) : A48 z 18 j = 0 := by
  simp [A48, Matrix.sum_apply, Matrix.smul_apply, cj_outside_18 _ _ hj]

theorem mixed_left656 (z : ℝ) :
    (Λ * A48 z) 18 18 = A48 z 18 18 + A48 z 33 18 := by
  rw [Matrix.mul_apply]
  simp only [lambda18_row, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem mixed_right656 (z : ℝ) :
    (A48 z * Λ) 18 18 = A48 z 18 18 + A48 z 18 33 := by
  rw [Matrix.mul_apply]
  simp only [lambda_col18, lambda18_row, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

set_option maxHeartbeats 400000 in
theorem square_diag656 (z : ℝ) :
    (A48 z * A48 z) 18 18 =
      A48 z 18 3 * A48 z 3 18 + A48 z 18 13 * A48 z 13 18 +
      A48 z 18 17 * A48 z 17 18 + A48 z 18 18 * A48 z 18 18 +
      A48 z 18 24 * A48 z 24 18 + A48 z 18 33 * A48 z 33 18 +
      A48 z 18 38 * A48 z 38 18 + A48 z 18 40 * A48 z 40 18 := by
  rw [Matrix.mul_apply, sum48_656]
  have hz0 : A48 z 18 0 = 0 := a_outside_18 z 0 (by rw [idx_value656_3]; decide)
  have hz1 : A48 z 18 1 = 0 := a_outside_18 z 1 (by rw [idx_value656_3]; decide)
  have hz2 : A48 z 18 2 = 0 := a_outside_18 z 2 (by rw [idx_value656_3]; decide)
  have hz4 : A48 z 18 4 = 0 := a_outside_18 z 4 (by rw [idx_value656_3]; decide)
  have hz5 : A48 z 18 5 = 0 := a_outside_18 z 5 (by rw [idx_value656_3]; decide)
  have hz6 : A48 z 18 6 = 0 := a_outside_18 z 6 (by rw [idx_value656_3]; decide)
  have hz7 : A48 z 18 7 = 0 := a_outside_18 z 7 (by rw [idx_value656_3]; decide)
  have hz8 : A48 z 18 8 = 0 := a_outside_18 z 8 (by rw [idx_value656_3]; decide)
  have hz9 : A48 z 18 9 = 0 := a_outside_18 z 9 (by rw [idx_value656_3]; decide)
  have hz10 : A48 z 18 10 = 0 := a_outside_18 z 10 (by rw [idx_value656_3]; decide)
  have hz11 : A48 z 18 11 = 0 := a_outside_18 z 11 (by rw [idx_value656_3]; decide)
  have hz12 : A48 z 18 12 = 0 := a_outside_18 z 12 (by rw [idx_value656_3]; decide)
  have hz14 : A48 z 18 14 = 0 := a_outside_18 z 14 (by rw [idx_value656_3]; decide)
  have hz15 : A48 z 18 15 = 0 := a_outside_18 z 15 (by rw [idx_value656_3]; decide)
  have hz16 : A48 z 18 16 = 0 := a_outside_18 z 16 (by rw [idx_value656_3]; decide)
  have hz19 : A48 z 18 19 = 0 := a_outside_18 z 19 (by rw [idx_value656_3]; decide)
  have hz20 : A48 z 18 20 = 0 := a_outside_18 z 20 (by rw [idx_value656_3]; decide)
  have hz21 : A48 z 18 21 = 0 := a_outside_18 z 21 (by rw [idx_value656_3]; decide)
  have hz22 : A48 z 18 22 = 0 := a_outside_18 z 22 (by rw [idx_value656_3]; decide)
  have hz23 : A48 z 18 23 = 0 := a_outside_18 z 23 (by rw [idx_value656_3]; decide)
  have hz25 : A48 z 18 25 = 0 := a_outside_18 z 25 (by rw [idx_value656_3]; decide)
  have hz26 : A48 z 18 26 = 0 := a_outside_18 z 26 (by rw [idx_value656_3]; decide)
  have hz27 : A48 z 18 27 = 0 := a_outside_18 z 27 (by rw [idx_value656_3]; decide)
  have hz28 : A48 z 18 28 = 0 := a_outside_18 z 28 (by rw [idx_value656_3]; decide)
  have hz29 : A48 z 18 29 = 0 := a_outside_18 z 29 (by rw [idx_value656_3]; decide)
  have hz30 : A48 z 18 30 = 0 := a_outside_18 z 30 (by rw [idx_value656_3]; decide)
  have hz31 : A48 z 18 31 = 0 := a_outside_18 z 31 (by rw [idx_value656_3]; decide)
  have hz32 : A48 z 18 32 = 0 := a_outside_18 z 32 (by rw [idx_value656_3]; decide)
  have hz34 : A48 z 18 34 = 0 := a_outside_18 z 34 (by rw [idx_value656_3]; decide)
  have hz35 : A48 z 18 35 = 0 := a_outside_18 z 35 (by rw [idx_value656_3]; decide)
  have hz36 : A48 z 18 36 = 0 := a_outside_18 z 36 (by rw [idx_value656_3]; decide)
  have hz37 : A48 z 18 37 = 0 := a_outside_18 z 37 (by rw [idx_value656_3]; decide)
  have hz39 : A48 z 18 39 = 0 := a_outside_18 z 39 (by rw [idx_value656_3]; decide)
  have hz41 : A48 z 18 41 = 0 := a_outside_18 z 41 (by rw [idx_value656_3]; decide)
  have hz42 : A48 z 18 42 = 0 := a_outside_18 z 42 (by rw [idx_value656_3]; decide)
  have hz43 : A48 z 18 43 = 0 := a_outside_18 z 43 (by rw [idx_value656_3]; decide)
  have hz44 : A48 z 18 44 = 0 := a_outside_18 z 44 (by rw [idx_value656_3]; decide)
  have hz45 : A48 z 18 45 = 0 := a_outside_18 z 45 (by rw [idx_value656_3]; decide)
  have hz46 : A48 z 18 46 = 0 := a_outside_18 z 46 (by rw [idx_value656_3]; decide)
  have hz47 : A48 z 18 47 = 0 := a_outside_18 z 47 (by rw [idx_value656_3]; decide)
  simp only [hz0, hz1, hz2, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hz11, hz12, hz14, hz15, hz16, hz19, hz20, hz21, hz22, hz23, hz25, hz26, hz27, hz28, hz29, hz30, hz31, hz32, hz34, hz35, hz36, hz37, hz39, hz41, hz42, hz43, hz44, hz45, hz46, hz47, zero_mul, zero_add, add_zero]
  ring

set_option maxHeartbeats 800000 in
theorem diagonal656 (z : ℝ) : Q z 18 18 = Pclear z 18 18 := by
  rw [q_18_18]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    n_diag656, mode18_diag, lambda18_row, sl_diag656, ll_diag656,
    mixed_left656, mixed_right656, square_diag656]
  norm_num [a_18_3, a_18_13, a_18_17, a_18_18, a_18_24, a_18_33, a_18_38, a_18_40,
    a_3_18, a_13_18, a_17_18, a_24_18, a_33_18, a_38_18, a_40_18, b_18_18,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, B557.pev, d, b, k, e, α, δ]
  <;> ring

end MW43Dense18Data656

import Dense04Embed

set_option autoImplicit false

open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal

namespace CPhysUnit557DenseRows04Polynomial275

theorem rawData_1 : rawData 1 = rawData 1 := rfl


theorem A_loc_2_0_0 (z : ℝ) :
    A_loc z 2 0 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_0_1 (z : ℝ) :
    A_loc z 2 0 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_0_2 (z : ℝ) :
    A_loc z 2 0 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_0_3 (z : ℝ) :
    A_loc z 2 0 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_0_4 (z : ℝ) :
    A_loc z 2 0 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_0_5 (z : ℝ) :
    A_loc z 2 0 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_0_6 (z : ℝ) :
    A_loc z 2 0 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_0_7 (z : ℝ) :
    A_loc z 2 0 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_0_8 (z : ℝ) :
    A_loc z 2 0 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_0_9 (z : ℝ) :
    A_loc z 2 0 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_1_0 (z : ℝ) :
    A_loc z 2 1 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_1_1 (z : ℝ) :
    A_loc z 2 1 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_1_2 (z : ℝ) :
    A_loc z 2 1 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_1_3 (z : ℝ) :
    A_loc z 2 1 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_1_4 (z : ℝ) :
    A_loc z 2 1 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_1_5 (z : ℝ) :
    A_loc z 2 1 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_1_6 (z : ℝ) :
    A_loc z 2 1 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_1_7 (z : ℝ) :
    A_loc z 2 1 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_1_8 (z : ℝ) :
    A_loc z 2 1 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_1_9 (z : ℝ) :
    A_loc z 2 1 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_2_0 (z : ℝ) :
    A_loc z 2 2 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_2_1 (z : ℝ) :
    A_loc z 2 2 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_2_2 (z : ℝ) :
    A_loc z 2 2 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_2_3 (z : ℝ) :
    A_loc z 2 2 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_2_4 (z : ℝ) :
    A_loc z 2 2 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_2_5 (z : ℝ) :
    A_loc z 2 2 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_2_6 (z : ℝ) :
    A_loc z 2 2 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_2_7 (z : ℝ) :
    A_loc z 2 2 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_2_8 (z : ℝ) :
    A_loc z 2 2 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_2_9 (z : ℝ) :
    A_loc z 2 2 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_3_0 (z : ℝ) :
    A_loc z 2 3 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_3_1 (z : ℝ) :
    A_loc z 2 3 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_3_2 (z : ℝ) :
    A_loc z 2 3 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_3_3 (z : ℝ) :
    A_loc z 2 3 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((5487/62500) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1803/40000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-19337/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((359/62500) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1529/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((39/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-49/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/125000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_3_4 (z : ℝ) :
    A_loc z 2 3 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_3_5 (z : ℝ) :
    A_loc z 2 3 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_3_6 (z : ℝ) :
    A_loc z 2 3 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_3_7 (z : ℝ) :
    A_loc z 2 3 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_3_8 (z : ℝ) :
    A_loc z 2 3 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((5487/62500) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1803/40000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-19337/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((359/62500) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1529/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((39/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-49/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/125000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_3_9 (z : ℝ) :
    A_loc z 2 3 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_4_0 (z : ℝ) :
    A_loc z 2 4 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_4_1 (z : ℝ) :
    A_loc z 2 4 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_4_2 (z : ℝ) :
    A_loc z 2 4 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_4_3 (z : ℝ) :
    A_loc z 2 4 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_4_4 (z : ℝ) :
    A_loc z 2 4 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_4_5 (z : ℝ) :
    A_loc z 2 4 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_4_6 (z : ℝ) :
    A_loc z 2 4 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_4_7 (z : ℝ) :
    A_loc z 2 4 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_4_8 (z : ℝ) :
    A_loc z 2 4 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_4_9 (z : ℝ) :
    A_loc z 2 4 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_5_0 (z : ℝ) :
    A_loc z 2 5 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_5_1 (z : ℝ) :
    A_loc z 2 5 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_5_2 (z : ℝ) :
    A_loc z 2 5 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_5_3 (z : ℝ) :
    A_loc z 2 5 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_5_4 (z : ℝ) :
    A_loc z 2 5 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_5_5 (z : ℝ) :
    A_loc z 2 5 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_5_6 (z : ℝ) :
    A_loc z 2 5 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_5_7 (z : ℝ) :
    A_loc z 2 5 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_5_8 (z : ℝ) :
    A_loc z 2 5 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_5_9 (z : ℝ) :
    A_loc z 2 5 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_6_0 (z : ℝ) :
    A_loc z 2 6 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_6_1 (z : ℝ) :
    A_loc z 2 6 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_6_2 (z : ℝ) :
    A_loc z 2 6 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_6_3 (z : ℝ) :
    A_loc z 2 6 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_6_4 (z : ℝ) :
    A_loc z 2 6 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_6_5 (z : ℝ) :
    A_loc z 2 6 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_6_6 (z : ℝ) :
    A_loc z 2 6 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_6_7 (z : ℝ) :
    A_loc z 2 6 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_6_8 (z : ℝ) :
    A_loc z 2 6 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_6_9 (z : ℝ) :
    A_loc z 2 6 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_7_0 (z : ℝ) :
    A_loc z 2 7 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_7_1 (z : ℝ) :
    A_loc z 2 7 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_7_2 (z : ℝ) :
    A_loc z 2 7 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_7_3 (z : ℝ) :
    A_loc z 2 7 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_7_4 (z : ℝ) :
    A_loc z 2 7 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_7_5 (z : ℝ) :
    A_loc z 2 7 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_7_6 (z : ℝ) :
    A_loc z 2 7 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_7_7 (z : ℝ) :
    A_loc z 2 7 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_7_8 (z : ℝ) :
    A_loc z 2 7 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_7_9 (z : ℝ) :
    A_loc z 2 7 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_8_0 (z : ℝ) :
    A_loc z 2 8 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_8_1 (z : ℝ) :
    A_loc z 2 8 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_8_2 (z : ℝ) :
    A_loc z 2 8 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_8_3 (z : ℝ) :
    A_loc z 2 8 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((5487/62500) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1803/40000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-19337/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((359/62500) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1529/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((39/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-49/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/125000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_8_4 (z : ℝ) :
    A_loc z 2 8 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_8_5 (z : ℝ) :
    A_loc z 2 8 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_8_6 (z : ℝ) :
    A_loc z 2 8 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_8_7 (z : ℝ) :
    A_loc z 2 8 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_8_8 (z : ℝ) :
    A_loc z 2 8 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((5487/62500) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1803/40000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-19337/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((359/62500) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1529/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((39/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-49/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/125000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_8_9 (z : ℝ) :
    A_loc z 2 8 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_9_0 (z : ℝ) :
    A_loc z 2 9 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_9_1 (z : ℝ) :
    A_loc z 2 9 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_9_2 (z : ℝ) :
    A_loc z 2 9 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_9_3 (z : ℝ) :
    A_loc z 2 9 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_9_4 (z : ℝ) :
    A_loc z 2 9 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_9_5 (z : ℝ) :
    A_loc z 2 9 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_9_6 (z : ℝ) :
    A_loc z 2 9 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_9_7 (z : ℝ) :
    A_loc z 2 9 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_9_8 (z : ℝ) :
    A_loc z 2 9 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_2_9_9 (z : ℝ) :
    A_loc z 2 9 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_0_0 (z : ℝ) :
    A_loc z 1 0 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_0_1 (z : ℝ) :
    A_loc z 1 0 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_0_2 (z : ℝ) :
    A_loc z 1 0 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_0_3 (z : ℝ) :
    A_loc z 1 0 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_0_4 (z : ℝ) :
    A_loc z 1 0 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_0_5 (z : ℝ) :
    A_loc z 1 0 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_0_6 (z : ℝ) :
    A_loc z 1 0 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_0_7 (z : ℝ) :
    A_loc z 1 0 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_0_8 (z : ℝ) :
    A_loc z 1 0 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_0_9 (z : ℝ) :
    A_loc z 1 0 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_1_0 (z : ℝ) :
    A_loc z 1 1 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_1_1 (z : ℝ) :
    A_loc z 1 1 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_1_2 (z : ℝ) :
    A_loc z 1 1 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_1_3 (z : ℝ) :
    A_loc z 1 1 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_1_4 (z : ℝ) :
    A_loc z 1 1 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_1_5 (z : ℝ) :
    A_loc z 1 1 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_1_6 (z : ℝ) :
    A_loc z 1 1 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_1_7 (z : ℝ) :
    A_loc z 1 1 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_1_8 (z : ℝ) :
    A_loc z 1 1 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_1_9 (z : ℝ) :
    A_loc z 1 1 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_2_0 (z : ℝ) :
    A_loc z 1 2 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_2_1 (z : ℝ) :
    A_loc z 1 2 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_2_2 (z : ℝ) :
    A_loc z 1 2 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_2_3 (z : ℝ) :
    A_loc z 1 2 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_2_4 (z : ℝ) :
    A_loc z 1 2 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_2_5 (z : ℝ) :
    A_loc z 1 2 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_2_6 (z : ℝ) :
    A_loc z 1 2 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_2_7 (z : ℝ) :
    A_loc z 1 2 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_2_8 (z : ℝ) :
    A_loc z 1 2 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_2_9 (z : ℝ) :
    A_loc z 1 2 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_3_0 (z : ℝ) :
    A_loc z 1 3 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_3_1 (z : ℝ) :
    A_loc z 1 3 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_3_2 (z : ℝ) :
    A_loc z 1 3 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_3_3 (z : ℝ) :
    A_loc z 1 3 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((5487/62500) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1803/40000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-19337/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((359/62500) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1529/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((39/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-49/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/125000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_3_4 (z : ℝ) :
    A_loc z 1 3 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_3_5 (z : ℝ) :
    A_loc z 1 3 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_3_6 (z : ℝ) :
    A_loc z 1 3 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_3_7 (z : ℝ) :
    A_loc z 1 3 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_3_8 (z : ℝ) :
    A_loc z 1 3 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-5487/62500) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-1803/40000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((19337/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-359/62500) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((1529/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-39/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((49/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/125000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_3_9 (z : ℝ) :
    A_loc z 1 3 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_4_0 (z : ℝ) :
    A_loc z 1 4 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_4_1 (z : ℝ) :
    A_loc z 1 4 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_4_2 (z : ℝ) :
    A_loc z 1 4 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_4_3 (z : ℝ) :
    A_loc z 1 4 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_4_4 (z : ℝ) :
    A_loc z 1 4 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_4_5 (z : ℝ) :
    A_loc z 1 4 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_4_6 (z : ℝ) :
    A_loc z 1 4 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_4_7 (z : ℝ) :
    A_loc z 1 4 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_4_8 (z : ℝ) :
    A_loc z 1 4 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_4_9 (z : ℝ) :
    A_loc z 1 4 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_5_0 (z : ℝ) :
    A_loc z 1 5 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_5_1 (z : ℝ) :
    A_loc z 1 5 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_5_2 (z : ℝ) :
    A_loc z 1 5 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_5_3 (z : ℝ) :
    A_loc z 1 5 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_5_4 (z : ℝ) :
    A_loc z 1 5 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_5_5 (z : ℝ) :
    A_loc z 1 5 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_5_6 (z : ℝ) :
    A_loc z 1 5 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_5_7 (z : ℝ) :
    A_loc z 1 5 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_5_8 (z : ℝ) :
    A_loc z 1 5 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_5_9 (z : ℝ) :
    A_loc z 1 5 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_6_0 (z : ℝ) :
    A_loc z 1 6 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_6_1 (z : ℝ) :
    A_loc z 1 6 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_6_2 (z : ℝ) :
    A_loc z 1 6 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_6_3 (z : ℝ) :
    A_loc z 1 6 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_6_4 (z : ℝ) :
    A_loc z 1 6 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_6_5 (z : ℝ) :
    A_loc z 1 6 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_6_6 (z : ℝ) :
    A_loc z 1 6 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_6_7 (z : ℝ) :
    A_loc z 1 6 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_6_8 (z : ℝ) :
    A_loc z 1 6 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_6_9 (z : ℝ) :
    A_loc z 1 6 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_7_0 (z : ℝ) :
    A_loc z 1 7 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_7_1 (z : ℝ) :
    A_loc z 1 7 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_7_2 (z : ℝ) :
    A_loc z 1 7 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_7_3 (z : ℝ) :
    A_loc z 1 7 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_7_4 (z : ℝ) :
    A_loc z 1 7 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_7_5 (z : ℝ) :
    A_loc z 1 7 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_7_6 (z : ℝ) :
    A_loc z 1 7 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_7_7 (z : ℝ) :
    A_loc z 1 7 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_7_8 (z : ℝ) :
    A_loc z 1 7 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_7_9 (z : ℝ) :
    A_loc z 1 7 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_8_0 (z : ℝ) :
    A_loc z 1 8 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_8_1 (z : ℝ) :
    A_loc z 1 8 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_8_2 (z : ℝ) :
    A_loc z 1 8 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_8_3 (z : ℝ) :
    A_loc z 1 8 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-5487/62500) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-1803/40000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((19337/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-359/62500) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((1529/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-39/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((49/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/125000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_8_4 (z : ℝ) :
    A_loc z 1 8 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_8_5 (z : ℝ) :
    A_loc z 1 8 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_8_6 (z : ℝ) :
    A_loc z 1 8 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_8_7 (z : ℝ) :
    A_loc z 1 8 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_8_8 (z : ℝ) :
    A_loc z 1 8 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((5487/62500) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1803/40000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-19337/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((359/62500) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-1529/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((39/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-49/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/125000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_8_9 (z : ℝ) :
    A_loc z 1 8 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_9_0 (z : ℝ) :
    A_loc z 1 9 0 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_9_1 (z : ℝ) :
    A_loc z 1 9 1 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_9_2 (z : ℝ) :
    A_loc z 1 9 2 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_9_3 (z : ℝ) :
    A_loc z 1 9 3 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_9_4 (z : ℝ) :
    A_loc z 1 9 4 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_9_5 (z : ℝ) :
    A_loc z 1 9 5 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_9_6 (z : ℝ) :
    A_loc z 1 9 6 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_9_7 (z : ℝ) :
    A_loc z 1 9 7 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_9_8 (z : ℝ) :
    A_loc z 1 9 8 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((20653/500000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((21171/1000000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-9099/1000000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((2707/1000000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-361/500000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((37/200000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-23/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/250000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem A_loc_1_9_9 (z : ℝ) :
    A_loc z 1 9 9 =
      (e z ^ (0 : Fin 8).val * d z ^ (7 - (0 : Fin 8).val)) * (((4859/250000) : ℚ) : ℝ) +
      (e z ^ (1 : Fin 8).val * d z ^ (7 - (1 : Fin 8).val)) * (((1243/125000) : ℚ) : ℝ) +
      (e z ^ (2 : Fin 8).val * d z ^ (7 - (2 : Fin 8).val)) * (((-2141/500000) : ℚ) : ℝ) +
      (e z ^ (3 : Fin 8).val * d z ^ (7 - (3 : Fin 8).val)) * (((319/250000) : ℚ) : ℝ) +
      (e z ^ (4 : Fin 8).val * d z ^ (7 - (4 : Fin 8).val)) * (((-341/1000000) : ℚ) : ℝ) +
      (e z ^ (5 : Fin 8).val * d z ^ (7 - (5 : Fin 8).val)) * (((87/1000000) : ℚ) : ℝ) +
      (e z ^ (6 : Fin 8).val * d z ^ (7 - (6 : Fin 8).val)) * (((-11/500000) : ℚ) : ℝ) +
      (e z ^ (7 : Fin 8).val * d z ^ (7 - (7 : Fin 8).val)) * (((3/500000) : ℚ) : ℝ) := by
  unfold A_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_2_1_0 (z : ℝ) :
    B_loc z 2 1 0 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_2_1_1 (z : ℝ) :
    B_loc z 2 1 1 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_2_1_2 (z : ℝ) :
    B_loc z 2 1 2 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_2_1_3 (z : ℝ) :
    B_loc z 2 1 3 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_2_1_4 (z : ℝ) :
    B_loc z 2 1 4 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_2_1_5 (z : ℝ) :
    B_loc z 2 1 5 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_2_1_6 (z : ℝ) :
    B_loc z 2 1 6 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_2_1_7 (z : ℝ) :
    B_loc z 2 1 7 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_2_1_8 (z : ℝ) :
    B_loc z 2 1 8 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_2_1_9 (z : ℝ) :
    B_loc z 2 1 9 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_1_6_0 (z : ℝ) :
    B_loc z 1 6 0 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_1_6_1 (z : ℝ) :
    B_loc z 1 6 1 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_1_6_2 (z : ℝ) :
    B_loc z 1 6 2 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_1_6_3 (z : ℝ) :
    B_loc z 1 6 3 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((-8809/500000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((-7391/1000000) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((3223/1000000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((-19/20000) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((1/4000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((-63/1000000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((1/62500) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((-1/250000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_1_6_4 (z : ℝ) :
    B_loc z 1 6 4 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((-4141/500000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((-3469/1000000) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((303/200000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((-7/15625) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((59/500000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((-3/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((7/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((-1/500000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_1_6_5 (z : ℝ) :
    B_loc z 1 6 5 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((-3493/1000000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((-19/15625) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((541/1000000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((-79/500000) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((41/1000000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((-1/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((3/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((-1/1000000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_1_6_6 (z : ℝ) :
    B_loc z 1 6 6 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((3493/1000000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((19/15625) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((-541/1000000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((79/500000) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((-41/1000000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((1/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((-3/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((1/1000000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_1_6_7 (z : ℝ) :
    B_loc z 1 6 7 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_1_6_8 (z : ℝ) :
    B_loc z 1 6 8 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((8809/500000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((7391/1000000) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((-3223/1000000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((19/20000) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((-1/4000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((63/1000000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((-1/62500) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((1/250000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

theorem B_loc_1_6_9 (z : ℝ) :
    B_loc z 1 6 9 =
      (2 * ((0 : Fin 8).val : ℝ) * e z ^ ((0 : Fin 8).val - 1) * d z ^ (8 - (0 : Fin 8).val)) * (((4141/500000) : ℚ) : ℝ) +
      (2 * ((1 : Fin 8).val : ℝ) * e z ^ ((1 : Fin 8).val - 1) * d z ^ (8 - (1 : Fin 8).val)) * (((3469/1000000) : ℚ) : ℝ) +
      (2 * ((2 : Fin 8).val : ℝ) * e z ^ ((2 : Fin 8).val - 1) * d z ^ (8 - (2 : Fin 8).val)) * (((-303/200000) : ℚ) : ℝ) +
      (2 * ((3 : Fin 8).val : ℝ) * e z ^ ((3 : Fin 8).val - 1) * d z ^ (8 - (3 : Fin 8).val)) * (((7/15625) : ℚ) : ℝ) +
      (2 * ((4 : Fin 8).val : ℝ) * e z ^ ((4 : Fin 8).val - 1) * d z ^ (8 - (4 : Fin 8).val)) * (((-59/500000) : ℚ) : ℝ) +
      (2 * ((5 : Fin 8).val : ℝ) * e z ^ ((5 : Fin 8).val - 1) * d z ^ (8 - (5 : Fin 8).val)) * (((3/100000) : ℚ) : ℝ) +
      (2 * ((6 : Fin 8).val : ℝ) * e z ^ ((6 : Fin 8).val - 1) * d z ^ (8 - (6 : Fin 8).val)) * (((-7/1000000) : ℚ) : ℝ) +
      (2 * ((7 : Fin 8).val : ℝ) * e z ^ ((7 : Fin 8).val - 1) * d z ^ (8 - (7 : Fin 8).val)) * (((1/500000) : ℚ) : ℝ) := by
  unfold B_loc rawAt
  rw [Fin.sum_univ_eight]
  rfl

end CPhysUnit557DenseRows04Polynomial275

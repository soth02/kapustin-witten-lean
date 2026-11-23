import Dense20Correction967
set_option autoImplicit false
open scoped BigOperators
namespace Dense20FullCoeff1967
open Dense20967

theorem raw_0_0 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 0 []).getD 0 0 =
  ([(3493/1000000), (19/15625), (-541/1000000), (79/500000), (-41/1000000), (1/100000), (-3/1000000), (1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_0_0 (z : ℝ) : aa1 z 0 0 =
  (e z ^ 0 * d z ^ 7) * ((3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 0 []).getD 0 0 : ℚ) : ℝ)) = _
  simp only [raw_0_0]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_0_1 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 0 []).getD 1 0 =
  ([(3493/1000000), (19/15625), (-541/1000000), (79/500000), (-41/1000000), (1/100000), (-3/1000000), (1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_0_1 (z : ℝ) : aa1 z 0 1 =
  (e z ^ 0 * d z ^ 7) * ((3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 0 []).getD 1 0 : ℚ) : ℝ)) = _
  simp only [raw_0_1]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_0_2 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 0 []).getD 2 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_0_2 (z : ℝ) : aa1 z 0 2 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 0 []).getD 2 0 : ℚ) : ℝ)) = _
  simp only [raw_0_2]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_0_3 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 0 []).getD 3 0 =
  ([(8809/500000), (7391/1000000), (-3223/1000000), (19/20000), (-1/4000), (63/1000000), (-1/62500), (1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_0_3 (z : ℝ) : aa1 z 0 3 =
  (e z ^ 0 * d z ^ 7) * ((8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 0 []).getD 3 0 : ℚ) : ℝ)) = _
  simp only [raw_0_3]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_0_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 0 []).getD 4 0 =
  ([(4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_0_4 (z : ℝ) : aa1 z 0 4 =
  (e z ^ 0 * d z ^ 7) * ((4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 0 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw_0_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_0_5 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 0 []).getD 5 0 =
  ([(3493/1000000), (19/15625), (-541/1000000), (79/500000), (-41/1000000), (1/100000), (-3/1000000), (1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_0_5 (z : ℝ) : aa1 z 0 5 =
  (e z ^ 0 * d z ^ 7) * ((3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 0 []).getD 5 0 : ℚ) : ℝ)) = _
  simp only [raw_0_5]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_0_6 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 0 []).getD 6 0 =
  ([(-3493/1000000), (-19/15625), (541/1000000), (-79/500000), (41/1000000), (-1/100000), (3/1000000), (-1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_0_6 (z : ℝ) : aa1 z 0 6 =
  (e z ^ 0 * d z ^ 7) * ((-3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 0 []).getD 6 0 : ℚ) : ℝ)) = _
  simp only [raw_0_6]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_0_7 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 0 []).getD 7 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_0_7 (z : ℝ) : aa1 z 0 7 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 0 []).getD 7 0 : ℚ) : ℝ)) = _
  simp only [raw_0_7]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_0_8 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 0 []).getD 8 0 =
  ([(-8809/500000), (-7391/1000000), (3223/1000000), (-19/20000), (1/4000), (-63/1000000), (1/62500), (-1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_0_8 (z : ℝ) : aa1 z 0 8 =
  (e z ^ 0 * d z ^ 7) * ((-8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 0 []).getD 8 0 : ℚ) : ℝ)) = _
  simp only [raw_0_8]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_0_9 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 0 []).getD 9 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_0_9 (z : ℝ) : aa1 z 0 9 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 0 []).getD 9 0 : ℚ) : ℝ)) = _
  simp only [raw_0_9]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_1_0 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 1 []).getD 0 0 =
  ([(3493/1000000), (19/15625), (-541/1000000), (79/500000), (-41/1000000), (1/100000), (-3/1000000), (1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_1_0 (z : ℝ) : aa1 z 1 0 =
  (e z ^ 0 * d z ^ 7) * ((3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 1 []).getD 0 0 : ℚ) : ℝ)) = _
  simp only [raw_1_0]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_1_1 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 1 []).getD 1 0 =
  ([(3493/1000000), (19/15625), (-541/1000000), (79/500000), (-41/1000000), (1/100000), (-3/1000000), (1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_1_1 (z : ℝ) : aa1 z 1 1 =
  (e z ^ 0 * d z ^ 7) * ((3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 1 []).getD 1 0 : ℚ) : ℝ)) = _
  simp only [raw_1_1]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_1_2 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 1 []).getD 2 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_1_2 (z : ℝ) : aa1 z 1 2 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 1 []).getD 2 0 : ℚ) : ℝ)) = _
  simp only [raw_1_2]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_1_3 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 1 []).getD 3 0 =
  ([(8809/500000), (7391/1000000), (-3223/1000000), (19/20000), (-1/4000), (63/1000000), (-1/62500), (1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_1_3 (z : ℝ) : aa1 z 1 3 =
  (e z ^ 0 * d z ^ 7) * ((8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 1 []).getD 3 0 : ℚ) : ℝ)) = _
  simp only [raw_1_3]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_1_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 1 []).getD 4 0 =
  ([(4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_1_4 (z : ℝ) : aa1 z 1 4 =
  (e z ^ 0 * d z ^ 7) * ((4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 1 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw_1_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_1_5 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 1 []).getD 5 0 =
  ([(3493/1000000), (19/15625), (-541/1000000), (79/500000), (-41/1000000), (1/100000), (-3/1000000), (1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_1_5 (z : ℝ) : aa1 z 1 5 =
  (e z ^ 0 * d z ^ 7) * ((3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 1 []).getD 5 0 : ℚ) : ℝ)) = _
  simp only [raw_1_5]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_1_6 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 1 []).getD 6 0 =
  ([(-3493/1000000), (-19/15625), (541/1000000), (-79/500000), (41/1000000), (-1/100000), (3/1000000), (-1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_1_6 (z : ℝ) : aa1 z 1 6 =
  (e z ^ 0 * d z ^ 7) * ((-3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 1 []).getD 6 0 : ℚ) : ℝ)) = _
  simp only [raw_1_6]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_1_7 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 1 []).getD 7 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_1_7 (z : ℝ) : aa1 z 1 7 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 1 []).getD 7 0 : ℚ) : ℝ)) = _
  simp only [raw_1_7]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_1_8 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 1 []).getD 8 0 =
  ([(-8809/500000), (-7391/1000000), (3223/1000000), (-19/20000), (1/4000), (-63/1000000), (1/62500), (-1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_1_8 (z : ℝ) : aa1 z 1 8 =
  (e z ^ 0 * d z ^ 7) * ((-8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 1 []).getD 8 0 : ℚ) : ℝ)) = _
  simp only [raw_1_8]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_1_9 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 1 []).getD 9 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_1_9 (z : ℝ) : aa1 z 1 9 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 1 []).getD 9 0 : ℚ) : ℝ)) = _
  simp only [raw_1_9]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_2_0 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 2 []).getD 0 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_2_0 (z : ℝ) : aa1 z 2 0 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 2 []).getD 0 0 : ℚ) : ℝ)) = _
  simp only [raw_2_0]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_2_1 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 2 []).getD 1 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_2_1 (z : ℝ) : aa1 z 2 1 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 2 []).getD 1 0 : ℚ) : ℝ)) = _
  simp only [raw_2_1]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_2_2 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 2 []).getD 2 0 =
  ([(4859/250000), (1243/125000), (-2141/500000), (319/250000), (-341/1000000), (87/1000000), (-11/500000), (3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_2_2 (z : ℝ) : aa1 z 2 2 =
  (e z ^ 0 * d z ^ 7) * ((4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 2 []).getD 2 0 : ℚ) : ℝ)) = _
  simp only [raw_2_2]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_2_3 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 2 []).getD 3 0 =
  ([(-20653/500000), (-21171/1000000), (9099/1000000), (-2707/1000000), (361/500000), (-37/200000), (23/500000), (-3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_2_3 (z : ℝ) : aa1 z 2 3 =
  (e z ^ 0 * d z ^ 7) * ((-20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 2 []).getD 3 0 : ℚ) : ℝ)) = _
  simp only [raw_2_3]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_2_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 2 []).getD 4 0 =
  ([(-4859/250000), (-1243/125000), (2141/500000), (-319/250000), (341/1000000), (-87/1000000), (11/500000), (-3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_2_4 (z : ℝ) : aa1 z 2 4 =
  (e z ^ 0 * d z ^ 7) * ((-4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 2 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw_2_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_2_5 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 2 []).getD 5 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_2_5 (z : ℝ) : aa1 z 2 5 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 2 []).getD 5 0 : ℚ) : ℝ)) = _
  simp only [raw_2_5]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_2_6 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 2 []).getD 6 0 =
  ([(4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_2_6 (z : ℝ) : aa1 z 2 6 =
  (e z ^ 0 * d z ^ 7) * ((4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 2 []).getD 6 0 : ℚ) : ℝ)) = _
  simp only [raw_2_6]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_2_7 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 2 []).getD 7 0 =
  ([(4859/250000), (1243/125000), (-2141/500000), (319/250000), (-341/1000000), (87/1000000), (-11/500000), (3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_2_7 (z : ℝ) : aa1 z 2 7 =
  (e z ^ 0 * d z ^ 7) * ((4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 2 []).getD 7 0 : ℚ) : ℝ)) = _
  simp only [raw_2_7]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_2_8 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 2 []).getD 8 0 =
  ([(20653/500000), (21171/1000000), (-9099/1000000), (2707/1000000), (-361/500000), (37/200000), (-23/500000), (3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_2_8 (z : ℝ) : aa1 z 2 8 =
  (e z ^ 0 * d z ^ 7) * ((20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 2 []).getD 8 0 : ℚ) : ℝ)) = _
  simp only [raw_2_8]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_2_9 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 2 []).getD 9 0 =
  ([(4859/250000), (1243/125000), (-2141/500000), (319/250000), (-341/1000000), (87/1000000), (-11/500000), (3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_2_9 (z : ℝ) : aa1 z 2 9 =
  (e z ^ 0 * d z ^ 7) * ((4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 2 []).getD 9 0 : ℚ) : ℝ)) = _
  simp only [raw_2_9]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_3_0 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 3 []).getD 0 0 =
  ([(8809/500000), (7391/1000000), (-3223/1000000), (19/20000), (-1/4000), (63/1000000), (-1/62500), (1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_3_0 (z : ℝ) : aa1 z 3 0 =
  (e z ^ 0 * d z ^ 7) * ((8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 3 []).getD 0 0 : ℚ) : ℝ)) = _
  simp only [raw_3_0]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_3_1 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 3 []).getD 1 0 =
  ([(8809/500000), (7391/1000000), (-3223/1000000), (19/20000), (-1/4000), (63/1000000), (-1/62500), (1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_3_1 (z : ℝ) : aa1 z 3 1 =
  (e z ^ 0 * d z ^ 7) * ((8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 3 []).getD 1 0 : ℚ) : ℝ)) = _
  simp only [raw_3_1]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_3_2 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 3 []).getD 2 0 =
  ([(-20653/500000), (-21171/1000000), (9099/1000000), (-2707/1000000), (361/500000), (-37/200000), (23/500000), (-3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_3_2 (z : ℝ) : aa1 z 3 2 =
  (e z ^ 0 * d z ^ 7) * ((-20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 3 []).getD 2 0 : ℚ) : ℝ)) = _
  simp only [raw_3_2]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_3_3 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 3 []).getD 3 0 =
  ([(5487/62500), (1803/40000), (-19337/1000000), (359/62500), (-1529/1000000), (39/100000), (-49/500000), (3/125000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_3_3 (z : ℝ) : aa1 z 3 3 =
  (e z ^ 0 * d z ^ 7) * ((5487/62500) : ℝ) + (e z ^ 1 * d z ^ 6) * ((1803/40000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-19337/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((359/62500) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-1529/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((39/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-49/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/125000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 3 []).getD 3 0 : ℚ) : ℝ)) = _
  simp only [raw_3_3]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_3_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 3 []).getD 4 0 =
  ([(20653/500000), (21171/1000000), (-9099/1000000), (2707/1000000), (-361/500000), (37/200000), (-23/500000), (3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_3_4 (z : ℝ) : aa1 z 3 4 =
  (e z ^ 0 * d z ^ 7) * ((20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 3 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw_3_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_3_5 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 3 []).getD 5 0 =
  ([(8809/500000), (7391/1000000), (-3223/1000000), (19/20000), (-1/4000), (63/1000000), (-1/62500), (1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_3_5 (z : ℝ) : aa1 z 3 5 =
  (e z ^ 0 * d z ^ 7) * ((8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 3 []).getD 5 0 : ℚ) : ℝ)) = _
  simp only [raw_3_5]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_3_6 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 3 []).getD 6 0 =
  ([(-8809/500000), (-7391/1000000), (3223/1000000), (-19/20000), (1/4000), (-63/1000000), (1/62500), (-1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_3_6 (z : ℝ) : aa1 z 3 6 =
  (e z ^ 0 * d z ^ 7) * ((-8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 3 []).getD 6 0 : ℚ) : ℝ)) = _
  simp only [raw_3_6]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_3_7 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 3 []).getD 7 0 =
  ([(-20653/500000), (-21171/1000000), (9099/1000000), (-2707/1000000), (361/500000), (-37/200000), (23/500000), (-3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_3_7 (z : ℝ) : aa1 z 3 7 =
  (e z ^ 0 * d z ^ 7) * ((-20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 3 []).getD 7 0 : ℚ) : ℝ)) = _
  simp only [raw_3_7]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_3_8 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 3 []).getD 8 0 =
  ([(-5487/62500), (-1803/40000), (19337/1000000), (-359/62500), (1529/1000000), (-39/100000), (49/500000), (-3/125000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_3_8 (z : ℝ) : aa1 z 3 8 =
  (e z ^ 0 * d z ^ 7) * ((-5487/62500) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-1803/40000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((19337/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-359/62500) : ℝ) + (e z ^ 4 * d z ^ 3) * ((1529/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-39/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((49/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/125000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 3 []).getD 8 0 : ℚ) : ℝ)) = _
  simp only [raw_3_8]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_3_9 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 3 []).getD 9 0 =
  ([(-20653/500000), (-21171/1000000), (9099/1000000), (-2707/1000000), (361/500000), (-37/200000), (23/500000), (-3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_3_9 (z : ℝ) : aa1 z 3 9 =
  (e z ^ 0 * d z ^ 7) * ((-20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 3 []).getD 9 0 : ℚ) : ℝ)) = _
  simp only [raw_3_9]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_4_0 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 0 0 =
  ([(4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_4_0 (z : ℝ) : aa1 z 4 0 =
  (e z ^ 0 * d z ^ 7) * ((4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 0 0 : ℚ) : ℝ)) = _
  simp only [raw_4_0]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_4_1 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 1 0 =
  ([(4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_4_1 (z : ℝ) : aa1 z 4 1 =
  (e z ^ 0 * d z ^ 7) * ((4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 1 0 : ℚ) : ℝ)) = _
  simp only [raw_4_1]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_4_2 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 2 0 =
  ([(-4859/250000), (-1243/125000), (2141/500000), (-319/250000), (341/1000000), (-87/1000000), (11/500000), (-3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_4_2 (z : ℝ) : aa1 z 4 2 =
  (e z ^ 0 * d z ^ 7) * ((-4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 2 0 : ℚ) : ℝ)) = _
  simp only [raw_4_2]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_4_3 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 3 0 =
  ([(20653/500000), (21171/1000000), (-9099/1000000), (2707/1000000), (-361/500000), (37/200000), (-23/500000), (3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_4_3 (z : ℝ) : aa1 z 4 3 =
  (e z ^ 0 * d z ^ 7) * ((20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 3 0 : ℚ) : ℝ)) = _
  simp only [raw_4_3]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_4_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 4 0 =
  ([(4859/250000), (1243/125000), (-2141/500000), (319/250000), (-341/1000000), (87/1000000), (-11/500000), (3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_4_4 (z : ℝ) : aa1 z 4 4 =
  (e z ^ 0 * d z ^ 7) * ((4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw_4_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_4_5 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 5 0 =
  ([(4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_4_5 (z : ℝ) : aa1 z 4 5 =
  (e z ^ 0 * d z ^ 7) * ((4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 5 0 : ℚ) : ℝ)) = _
  simp only [raw_4_5]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_4_6 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 6 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_4_6 (z : ℝ) : aa1 z 4 6 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 6 0 : ℚ) : ℝ)) = _
  simp only [raw_4_6]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_4_7 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 7 0 =
  ([(-4859/250000), (-1243/125000), (2141/500000), (-319/250000), (341/1000000), (-87/1000000), (11/500000), (-3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_4_7 (z : ℝ) : aa1 z 4 7 =
  (e z ^ 0 * d z ^ 7) * ((-4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 7 0 : ℚ) : ℝ)) = _
  simp only [raw_4_7]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_4_8 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 8 0 =
  ([(-20653/500000), (-21171/1000000), (9099/1000000), (-2707/1000000), (361/500000), (-37/200000), (23/500000), (-3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_4_8 (z : ℝ) : aa1 z 4 8 =
  (e z ^ 0 * d z ^ 7) * ((-20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 8 0 : ℚ) : ℝ)) = _
  simp only [raw_4_8]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_4_9 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 9 0 =
  ([(-4859/250000), (-1243/125000), (2141/500000), (-319/250000), (341/1000000), (-87/1000000), (11/500000), (-3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_4_9 (z : ℝ) : aa1 z 4 9 =
  (e z ^ 0 * d z ^ 7) * ((-4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 9 0 : ℚ) : ℝ)) = _
  simp only [raw_4_9]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_5_0 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 5 []).getD 0 0 =
  ([(3493/1000000), (19/15625), (-541/1000000), (79/500000), (-41/1000000), (1/100000), (-3/1000000), (1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_5_0 (z : ℝ) : aa1 z 5 0 =
  (e z ^ 0 * d z ^ 7) * ((3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 5 []).getD 0 0 : ℚ) : ℝ)) = _
  simp only [raw_5_0]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_5_1 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 5 []).getD 1 0 =
  ([(3493/1000000), (19/15625), (-541/1000000), (79/500000), (-41/1000000), (1/100000), (-3/1000000), (1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_5_1 (z : ℝ) : aa1 z 5 1 =
  (e z ^ 0 * d z ^ 7) * ((3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 5 []).getD 1 0 : ℚ) : ℝ)) = _
  simp only [raw_5_1]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_5_2 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 5 []).getD 2 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_5_2 (z : ℝ) : aa1 z 5 2 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 5 []).getD 2 0 : ℚ) : ℝ)) = _
  simp only [raw_5_2]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_5_3 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 5 []).getD 3 0 =
  ([(8809/500000), (7391/1000000), (-3223/1000000), (19/20000), (-1/4000), (63/1000000), (-1/62500), (1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_5_3 (z : ℝ) : aa1 z 5 3 =
  (e z ^ 0 * d z ^ 7) * ((8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 5 []).getD 3 0 : ℚ) : ℝ)) = _
  simp only [raw_5_3]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_5_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 5 []).getD 4 0 =
  ([(4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_5_4 (z : ℝ) : aa1 z 5 4 =
  (e z ^ 0 * d z ^ 7) * ((4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 5 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw_5_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_5_5 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 5 []).getD 5 0 =
  ([(3493/1000000), (19/15625), (-541/1000000), (79/500000), (-41/1000000), (1/100000), (-3/1000000), (1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_5_5 (z : ℝ) : aa1 z 5 5 =
  (e z ^ 0 * d z ^ 7) * ((3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 5 []).getD 5 0 : ℚ) : ℝ)) = _
  simp only [raw_5_5]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_5_6 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 5 []).getD 6 0 =
  ([(-3493/1000000), (-19/15625), (541/1000000), (-79/500000), (41/1000000), (-1/100000), (3/1000000), (-1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_5_6 (z : ℝ) : aa1 z 5 6 =
  (e z ^ 0 * d z ^ 7) * ((-3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 5 []).getD 6 0 : ℚ) : ℝ)) = _
  simp only [raw_5_6]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_5_7 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 5 []).getD 7 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_5_7 (z : ℝ) : aa1 z 5 7 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 5 []).getD 7 0 : ℚ) : ℝ)) = _
  simp only [raw_5_7]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_5_8 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 5 []).getD 8 0 =
  ([(-8809/500000), (-7391/1000000), (3223/1000000), (-19/20000), (1/4000), (-63/1000000), (1/62500), (-1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_5_8 (z : ℝ) : aa1 z 5 8 =
  (e z ^ 0 * d z ^ 7) * ((-8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 5 []).getD 8 0 : ℚ) : ℝ)) = _
  simp only [raw_5_8]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_5_9 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 5 []).getD 9 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_5_9 (z : ℝ) : aa1 z 5 9 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 5 []).getD 9 0 : ℚ) : ℝ)) = _
  simp only [raw_5_9]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_6_0 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 6 []).getD 0 0 =
  ([(-3493/1000000), (-19/15625), (541/1000000), (-79/500000), (41/1000000), (-1/100000), (3/1000000), (-1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_6_0 (z : ℝ) : aa1 z 6 0 =
  (e z ^ 0 * d z ^ 7) * ((-3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 6 []).getD 0 0 : ℚ) : ℝ)) = _
  simp only [raw_6_0]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_6_1 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 6 []).getD 1 0 =
  ([(-3493/1000000), (-19/15625), (541/1000000), (-79/500000), (41/1000000), (-1/100000), (3/1000000), (-1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_6_1 (z : ℝ) : aa1 z 6 1 =
  (e z ^ 0 * d z ^ 7) * ((-3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 6 []).getD 1 0 : ℚ) : ℝ)) = _
  simp only [raw_6_1]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_6_2 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 6 []).getD 2 0 =
  ([(4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_6_2 (z : ℝ) : aa1 z 6 2 =
  (e z ^ 0 * d z ^ 7) * ((4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 6 []).getD 2 0 : ℚ) : ℝ)) = _
  simp only [raw_6_2]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_6_3 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 6 []).getD 3 0 =
  ([(-8809/500000), (-7391/1000000), (3223/1000000), (-19/20000), (1/4000), (-63/1000000), (1/62500), (-1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_6_3 (z : ℝ) : aa1 z 6 3 =
  (e z ^ 0 * d z ^ 7) * ((-8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 6 []).getD 3 0 : ℚ) : ℝ)) = _
  simp only [raw_6_3]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_6_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 6 []).getD 4 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_6_4 (z : ℝ) : aa1 z 6 4 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 6 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw_6_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_6_5 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 6 []).getD 5 0 =
  ([(-3493/1000000), (-19/15625), (541/1000000), (-79/500000), (41/1000000), (-1/100000), (3/1000000), (-1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_6_5 (z : ℝ) : aa1 z 6 5 =
  (e z ^ 0 * d z ^ 7) * ((-3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 6 []).getD 5 0 : ℚ) : ℝ)) = _
  simp only [raw_6_5]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_6_6 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 6 []).getD 6 0 =
  ([(3493/1000000), (19/15625), (-541/1000000), (79/500000), (-41/1000000), (1/100000), (-3/1000000), (1/1000000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_6_6 (z : ℝ) : aa1 z 6 6 =
  (e z ^ 0 * d z ^ 7) * ((3493/1000000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((19/15625) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-541/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((79/500000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-41/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((1/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-3/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/1000000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 6 []).getD 6 0 : ℚ) : ℝ)) = _
  simp only [raw_6_6]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_6_7 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 6 []).getD 7 0 =
  ([(4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_6_7 (z : ℝ) : aa1 z 6 7 =
  (e z ^ 0 * d z ^ 7) * ((4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 6 []).getD 7 0 : ℚ) : ℝ)) = _
  simp only [raw_6_7]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_6_8 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 6 []).getD 8 0 =
  ([(8809/500000), (7391/1000000), (-3223/1000000), (19/20000), (-1/4000), (63/1000000), (-1/62500), (1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_6_8 (z : ℝ) : aa1 z 6 8 =
  (e z ^ 0 * d z ^ 7) * ((8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 6 []).getD 8 0 : ℚ) : ℝ)) = _
  simp only [raw_6_8]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_6_9 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 6 []).getD 9 0 =
  ([(4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_6_9 (z : ℝ) : aa1 z 6 9 =
  (e z ^ 0 * d z ^ 7) * ((4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 6 []).getD 9 0 : ℚ) : ℝ)) = _
  simp only [raw_6_9]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_7_0 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 7 []).getD 0 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_7_0 (z : ℝ) : aa1 z 7 0 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 7 []).getD 0 0 : ℚ) : ℝ)) = _
  simp only [raw_7_0]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_7_1 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 7 []).getD 1 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_7_1 (z : ℝ) : aa1 z 7 1 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 7 []).getD 1 0 : ℚ) : ℝ)) = _
  simp only [raw_7_1]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_7_2 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 7 []).getD 2 0 =
  ([(4859/250000), (1243/125000), (-2141/500000), (319/250000), (-341/1000000), (87/1000000), (-11/500000), (3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_7_2 (z : ℝ) : aa1 z 7 2 =
  (e z ^ 0 * d z ^ 7) * ((4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 7 []).getD 2 0 : ℚ) : ℝ)) = _
  simp only [raw_7_2]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_7_3 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 7 []).getD 3 0 =
  ([(-20653/500000), (-21171/1000000), (9099/1000000), (-2707/1000000), (361/500000), (-37/200000), (23/500000), (-3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_7_3 (z : ℝ) : aa1 z 7 3 =
  (e z ^ 0 * d z ^ 7) * ((-20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 7 []).getD 3 0 : ℚ) : ℝ)) = _
  simp only [raw_7_3]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_7_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 7 []).getD 4 0 =
  ([(-4859/250000), (-1243/125000), (2141/500000), (-319/250000), (341/1000000), (-87/1000000), (11/500000), (-3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_7_4 (z : ℝ) : aa1 z 7 4 =
  (e z ^ 0 * d z ^ 7) * ((-4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 7 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw_7_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_7_5 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 7 []).getD 5 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_7_5 (z : ℝ) : aa1 z 7 5 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 7 []).getD 5 0 : ℚ) : ℝ)) = _
  simp only [raw_7_5]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_7_6 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 7 []).getD 6 0 =
  ([(4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_7_6 (z : ℝ) : aa1 z 7 6 =
  (e z ^ 0 * d z ^ 7) * ((4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 7 []).getD 6 0 : ℚ) : ℝ)) = _
  simp only [raw_7_6]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_7_7 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 7 []).getD 7 0 =
  ([(4859/250000), (1243/125000), (-2141/500000), (319/250000), (-341/1000000), (87/1000000), (-11/500000), (3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_7_7 (z : ℝ) : aa1 z 7 7 =
  (e z ^ 0 * d z ^ 7) * ((4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 7 []).getD 7 0 : ℚ) : ℝ)) = _
  simp only [raw_7_7]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_7_8 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 7 []).getD 8 0 =
  ([(20653/500000), (21171/1000000), (-9099/1000000), (2707/1000000), (-361/500000), (37/200000), (-23/500000), (3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_7_8 (z : ℝ) : aa1 z 7 8 =
  (e z ^ 0 * d z ^ 7) * ((20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 7 []).getD 8 0 : ℚ) : ℝ)) = _
  simp only [raw_7_8]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_7_9 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 7 []).getD 9 0 =
  ([(4859/250000), (1243/125000), (-2141/500000), (319/250000), (-341/1000000), (87/1000000), (-11/500000), (3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_7_9 (z : ℝ) : aa1 z 7 9 =
  (e z ^ 0 * d z ^ 7) * ((4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 7 []).getD 9 0 : ℚ) : ℝ)) = _
  simp only [raw_7_9]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_8_0 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 8 []).getD 0 0 =
  ([(-8809/500000), (-7391/1000000), (3223/1000000), (-19/20000), (1/4000), (-63/1000000), (1/62500), (-1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_8_0 (z : ℝ) : aa1 z 8 0 =
  (e z ^ 0 * d z ^ 7) * ((-8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 8 []).getD 0 0 : ℚ) : ℝ)) = _
  simp only [raw_8_0]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_8_1 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 8 []).getD 1 0 =
  ([(-8809/500000), (-7391/1000000), (3223/1000000), (-19/20000), (1/4000), (-63/1000000), (1/62500), (-1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_8_1 (z : ℝ) : aa1 z 8 1 =
  (e z ^ 0 * d z ^ 7) * ((-8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 8 []).getD 1 0 : ℚ) : ℝ)) = _
  simp only [raw_8_1]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_8_2 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 8 []).getD 2 0 =
  ([(20653/500000), (21171/1000000), (-9099/1000000), (2707/1000000), (-361/500000), (37/200000), (-23/500000), (3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_8_2 (z : ℝ) : aa1 z 8 2 =
  (e z ^ 0 * d z ^ 7) * ((20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 8 []).getD 2 0 : ℚ) : ℝ)) = _
  simp only [raw_8_2]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_8_3 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 8 []).getD 3 0 =
  ([(-5487/62500), (-1803/40000), (19337/1000000), (-359/62500), (1529/1000000), (-39/100000), (49/500000), (-3/125000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_8_3 (z : ℝ) : aa1 z 8 3 =
  (e z ^ 0 * d z ^ 7) * ((-5487/62500) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-1803/40000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((19337/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-359/62500) : ℝ) + (e z ^ 4 * d z ^ 3) * ((1529/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-39/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((49/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/125000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 8 []).getD 3 0 : ℚ) : ℝ)) = _
  simp only [raw_8_3]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_8_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 8 []).getD 4 0 =
  ([(-20653/500000), (-21171/1000000), (9099/1000000), (-2707/1000000), (361/500000), (-37/200000), (23/500000), (-3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_8_4 (z : ℝ) : aa1 z 8 4 =
  (e z ^ 0 * d z ^ 7) * ((-20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 8 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw_8_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_8_5 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 8 []).getD 5 0 =
  ([(-8809/500000), (-7391/1000000), (3223/1000000), (-19/20000), (1/4000), (-63/1000000), (1/62500), (-1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_8_5 (z : ℝ) : aa1 z 8 5 =
  (e z ^ 0 * d z ^ 7) * ((-8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 8 []).getD 5 0 : ℚ) : ℝ)) = _
  simp only [raw_8_5]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_8_6 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 8 []).getD 6 0 =
  ([(8809/500000), (7391/1000000), (-3223/1000000), (19/20000), (-1/4000), (63/1000000), (-1/62500), (1/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_8_6 (z : ℝ) : aa1 z 8 6 =
  (e z ^ 0 * d z ^ 7) * ((8809/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((7391/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-3223/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((19/20000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-1/4000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((63/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-1/62500) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 8 []).getD 6 0 : ℚ) : ℝ)) = _
  simp only [raw_8_6]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_8_7 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 8 []).getD 7 0 =
  ([(20653/500000), (21171/1000000), (-9099/1000000), (2707/1000000), (-361/500000), (37/200000), (-23/500000), (3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_8_7 (z : ℝ) : aa1 z 8 7 =
  (e z ^ 0 * d z ^ 7) * ((20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 8 []).getD 7 0 : ℚ) : ℝ)) = _
  simp only [raw_8_7]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_8_8 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 8 []).getD 8 0 =
  ([(5487/62500), (1803/40000), (-19337/1000000), (359/62500), (-1529/1000000), (39/100000), (-49/500000), (3/125000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_8_8 (z : ℝ) : aa1 z 8 8 =
  (e z ^ 0 * d z ^ 7) * ((5487/62500) : ℝ) + (e z ^ 1 * d z ^ 6) * ((1803/40000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-19337/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((359/62500) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-1529/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((39/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-49/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/125000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 8 []).getD 8 0 : ℚ) : ℝ)) = _
  simp only [raw_8_8]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_8_9 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 8 []).getD 9 0 =
  ([(20653/500000), (21171/1000000), (-9099/1000000), (2707/1000000), (-361/500000), (37/200000), (-23/500000), (3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_8_9 (z : ℝ) : aa1 z 8 9 =
  (e z ^ 0 * d z ^ 7) * ((20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 8 []).getD 9 0 : ℚ) : ℝ)) = _
  simp only [raw_8_9]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_9_0 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 9 []).getD 0 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_9_0 (z : ℝ) : aa1 z 9 0 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 9 []).getD 0 0 : ℚ) : ℝ)) = _
  simp only [raw_9_0]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_9_1 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 9 []).getD 1 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_9_1 (z : ℝ) : aa1 z 9 1 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 9 []).getD 1 0 : ℚ) : ℝ)) = _
  simp only [raw_9_1]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_9_2 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 9 []).getD 2 0 =
  ([(4859/250000), (1243/125000), (-2141/500000), (319/250000), (-341/1000000), (87/1000000), (-11/500000), (3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_9_2 (z : ℝ) : aa1 z 9 2 =
  (e z ^ 0 * d z ^ 7) * ((4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 9 []).getD 2 0 : ℚ) : ℝ)) = _
  simp only [raw_9_2]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_9_3 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 9 []).getD 3 0 =
  ([(-20653/500000), (-21171/1000000), (9099/1000000), (-2707/1000000), (361/500000), (-37/200000), (23/500000), (-3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_9_3 (z : ℝ) : aa1 z 9 3 =
  (e z ^ 0 * d z ^ 7) * ((-20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 9 []).getD 3 0 : ℚ) : ℝ)) = _
  simp only [raw_9_3]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_9_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 9 []).getD 4 0 =
  ([(-4859/250000), (-1243/125000), (2141/500000), (-319/250000), (341/1000000), (-87/1000000), (11/500000), (-3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_9_4 (z : ℝ) : aa1 z 9 4 =
  (e z ^ 0 * d z ^ 7) * ((-4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 9 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw_9_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_9_5 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 9 []).getD 5 0 =
  ([(-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_9_5 (z : ℝ) : aa1 z 9 5 =
  (e z ^ 0 * d z ^ 7) * ((-4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((-3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((-7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((-3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 9 []).getD 5 0 : ℚ) : ℝ)) = _
  simp only [raw_9_5]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_9_6 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 9 []).getD 6 0 =
  ([(4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_9_6 (z : ℝ) : aa1 z 9 6 =
  (e z ^ 0 * d z ^ 7) * ((4141/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((3469/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-303/200000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((7/15625) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-59/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((3/100000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-7/1000000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 9 []).getD 6 0 : ℚ) : ℝ)) = _
  simp only [raw_9_6]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_9_7 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 9 []).getD 7 0 =
  ([(4859/250000), (1243/125000), (-2141/500000), (319/250000), (-341/1000000), (87/1000000), (-11/500000), (3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_9_7 (z : ℝ) : aa1 z 9 7 =
  (e z ^ 0 * d z ^ 7) * ((4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 9 []).getD 7 0 : ℚ) : ℝ)) = _
  simp only [raw_9_7]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_9_8 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 9 []).getD 8 0 =
  ([(20653/500000), (21171/1000000), (-9099/1000000), (2707/1000000), (-361/500000), (37/200000), (-23/500000), (3/250000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_9_8 (z : ℝ) : aa1 z 9 8 =
  (e z ^ 0 * d z ^ 7) * ((20653/500000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((21171/1000000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-9099/1000000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((2707/1000000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-361/500000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((37/200000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-23/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/250000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 9 []).getD 8 0 : ℚ) : ℝ)) = _
  simp only [raw_9_8]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw_9_9 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 9 []).getD 9 0 =
  ([(4859/250000), (1243/125000), (-2141/500000), (319/250000), (-341/1000000), (87/1000000), (-11/500000), (3/500000)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem a1_9_9 (z : ℝ) : aa1 z 9 9 =
  (e z ^ 0 * d z ^ 7) * ((4859/250000) : ℝ) + (e z ^ 1 * d z ^ 6) * ((1243/125000) : ℝ) + (e z ^ 2 * d z ^ 5) * ((-2141/500000) : ℝ) + (e z ^ 3 * d z ^ 4) * ((319/250000) : ℝ) + (e z ^ 4 * d z ^ 3) * ((-341/1000000) : ℝ) + (e z ^ 5 * d z ^ 2) * ((87/1000000) : ℝ) + (e z ^ 6 * d z ^ 1) * ((-11/500000) : ℝ) + (e z ^ 7 * d z ^ 0) * ((3/500000) : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 9 []).getD 9 0 : ℚ) : ℝ)) = _
  simp only [raw_9_9]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem b1_0 (z : ℝ) : bb1 z 4 0 =
  (2*(0:ℝ)*e z ^ 0*d z ^ 8) * ((4141/500000) : ℝ) + (2*(1:ℝ)*e z ^ 0*d z ^ 7) * ((3469/1000000) : ℝ) + (2*(2:ℝ)*e z ^ 1*d z ^ 6) * ((-303/200000) : ℝ) + (2*(3:ℝ)*e z ^ 2*d z ^ 5) * ((7/15625) : ℝ) + (2*(4:ℝ)*e z ^ 3*d z ^ 4) * ((-59/500000) : ℝ) + (2*(5:ℝ)*e z ^ 4*d z ^ 3) * ((3/100000) : ℝ) + (2*(6:ℝ)*e z ^ 5*d z ^ 2) * ((-7/1000000) : ℝ) + (2*(7:ℝ)*e z ^ 6*d z ^ 1) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 0 0 : ℚ) : ℝ)) = _
  simp only [raw_4_0]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem b1_1 (z : ℝ) : bb1 z 4 1 =
  (2*(0:ℝ)*e z ^ 0*d z ^ 8) * ((4141/500000) : ℝ) + (2*(1:ℝ)*e z ^ 0*d z ^ 7) * ((3469/1000000) : ℝ) + (2*(2:ℝ)*e z ^ 1*d z ^ 6) * ((-303/200000) : ℝ) + (2*(3:ℝ)*e z ^ 2*d z ^ 5) * ((7/15625) : ℝ) + (2*(4:ℝ)*e z ^ 3*d z ^ 4) * ((-59/500000) : ℝ) + (2*(5:ℝ)*e z ^ 4*d z ^ 3) * ((3/100000) : ℝ) + (2*(6:ℝ)*e z ^ 5*d z ^ 2) * ((-7/1000000) : ℝ) + (2*(7:ℝ)*e z ^ 6*d z ^ 1) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 1 0 : ℚ) : ℝ)) = _
  simp only [raw_4_1]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem b1_2 (z : ℝ) : bb1 z 4 2 =
  (2*(0:ℝ)*e z ^ 0*d z ^ 8) * ((-4859/250000) : ℝ) + (2*(1:ℝ)*e z ^ 0*d z ^ 7) * ((-1243/125000) : ℝ) + (2*(2:ℝ)*e z ^ 1*d z ^ 6) * ((2141/500000) : ℝ) + (2*(3:ℝ)*e z ^ 2*d z ^ 5) * ((-319/250000) : ℝ) + (2*(4:ℝ)*e z ^ 3*d z ^ 4) * ((341/1000000) : ℝ) + (2*(5:ℝ)*e z ^ 4*d z ^ 3) * ((-87/1000000) : ℝ) + (2*(6:ℝ)*e z ^ 5*d z ^ 2) * ((11/500000) : ℝ) + (2*(7:ℝ)*e z ^ 6*d z ^ 1) * ((-3/500000) : ℝ) := by
  change (∑ l : Fin 8, (2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 2 0 : ℚ) : ℝ)) = _
  simp only [raw_4_2]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem b1_3 (z : ℝ) : bb1 z 4 3 =
  (2*(0:ℝ)*e z ^ 0*d z ^ 8) * ((20653/500000) : ℝ) + (2*(1:ℝ)*e z ^ 0*d z ^ 7) * ((21171/1000000) : ℝ) + (2*(2:ℝ)*e z ^ 1*d z ^ 6) * ((-9099/1000000) : ℝ) + (2*(3:ℝ)*e z ^ 2*d z ^ 5) * ((2707/1000000) : ℝ) + (2*(4:ℝ)*e z ^ 3*d z ^ 4) * ((-361/500000) : ℝ) + (2*(5:ℝ)*e z ^ 4*d z ^ 3) * ((37/200000) : ℝ) + (2*(6:ℝ)*e z ^ 5*d z ^ 2) * ((-23/500000) : ℝ) + (2*(7:ℝ)*e z ^ 6*d z ^ 1) * ((3/250000) : ℝ) := by
  change (∑ l : Fin 8, (2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 3 0 : ℚ) : ℝ)) = _
  simp only [raw_4_3]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem b1_4 (z : ℝ) : bb1 z 4 4 =
  (2*(0:ℝ)*e z ^ 0*d z ^ 8) * ((4859/250000) : ℝ) + (2*(1:ℝ)*e z ^ 0*d z ^ 7) * ((1243/125000) : ℝ) + (2*(2:ℝ)*e z ^ 1*d z ^ 6) * ((-2141/500000) : ℝ) + (2*(3:ℝ)*e z ^ 2*d z ^ 5) * ((319/250000) : ℝ) + (2*(4:ℝ)*e z ^ 3*d z ^ 4) * ((-341/1000000) : ℝ) + (2*(5:ℝ)*e z ^ 4*d z ^ 3) * ((87/1000000) : ℝ) + (2*(6:ℝ)*e z ^ 5*d z ^ 2) * ((-11/500000) : ℝ) + (2*(7:ℝ)*e z ^ 6*d z ^ 1) * ((3/500000) : ℝ) := by
  change (∑ l : Fin 8, (2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw_4_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem b1_5 (z : ℝ) : bb1 z 4 5 =
  (2*(0:ℝ)*e z ^ 0*d z ^ 8) * ((4141/500000) : ℝ) + (2*(1:ℝ)*e z ^ 0*d z ^ 7) * ((3469/1000000) : ℝ) + (2*(2:ℝ)*e z ^ 1*d z ^ 6) * ((-303/200000) : ℝ) + (2*(3:ℝ)*e z ^ 2*d z ^ 5) * ((7/15625) : ℝ) + (2*(4:ℝ)*e z ^ 3*d z ^ 4) * ((-59/500000) : ℝ) + (2*(5:ℝ)*e z ^ 4*d z ^ 3) * ((3/100000) : ℝ) + (2*(6:ℝ)*e z ^ 5*d z ^ 2) * ((-7/1000000) : ℝ) + (2*(7:ℝ)*e z ^ 6*d z ^ 1) * ((1/500000) : ℝ) := by
  change (∑ l : Fin 8, (2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 5 0 : ℚ) : ℝ)) = _
  simp only [raw_4_5]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem b1_6 (z : ℝ) : bb1 z 4 6 =
  (2*(0:ℝ)*e z ^ 0*d z ^ 8) * ((-4141/500000) : ℝ) + (2*(1:ℝ)*e z ^ 0*d z ^ 7) * ((-3469/1000000) : ℝ) + (2*(2:ℝ)*e z ^ 1*d z ^ 6) * ((303/200000) : ℝ) + (2*(3:ℝ)*e z ^ 2*d z ^ 5) * ((-7/15625) : ℝ) + (2*(4:ℝ)*e z ^ 3*d z ^ 4) * ((59/500000) : ℝ) + (2*(5:ℝ)*e z ^ 4*d z ^ 3) * ((-3/100000) : ℝ) + (2*(6:ℝ)*e z ^ 5*d z ^ 2) * ((7/1000000) : ℝ) + (2*(7:ℝ)*e z ^ 6*d z ^ 1) * ((-1/500000) : ℝ) := by
  change (∑ l : Fin 8, (2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 6 0 : ℚ) : ℝ)) = _
  simp only [raw_4_6]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem b1_7 (z : ℝ) : bb1 z 4 7 =
  (2*(0:ℝ)*e z ^ 0*d z ^ 8) * ((-4859/250000) : ℝ) + (2*(1:ℝ)*e z ^ 0*d z ^ 7) * ((-1243/125000) : ℝ) + (2*(2:ℝ)*e z ^ 1*d z ^ 6) * ((2141/500000) : ℝ) + (2*(3:ℝ)*e z ^ 2*d z ^ 5) * ((-319/250000) : ℝ) + (2*(4:ℝ)*e z ^ 3*d z ^ 4) * ((341/1000000) : ℝ) + (2*(5:ℝ)*e z ^ 4*d z ^ 3) * ((-87/1000000) : ℝ) + (2*(6:ℝ)*e z ^ 5*d z ^ 2) * ((11/500000) : ℝ) + (2*(7:ℝ)*e z ^ 6*d z ^ 1) * ((-3/500000) : ℝ) := by
  change (∑ l : Fin 8, (2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 7 0 : ℚ) : ℝ)) = _
  simp only [raw_4_7]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem b1_8 (z : ℝ) : bb1 z 4 8 =
  (2*(0:ℝ)*e z ^ 0*d z ^ 8) * ((-20653/500000) : ℝ) + (2*(1:ℝ)*e z ^ 0*d z ^ 7) * ((-21171/1000000) : ℝ) + (2*(2:ℝ)*e z ^ 1*d z ^ 6) * ((9099/1000000) : ℝ) + (2*(3:ℝ)*e z ^ 2*d z ^ 5) * ((-2707/1000000) : ℝ) + (2*(4:ℝ)*e z ^ 3*d z ^ 4) * ((361/500000) : ℝ) + (2*(5:ℝ)*e z ^ 4*d z ^ 3) * ((-37/200000) : ℝ) + (2*(6:ℝ)*e z ^ 5*d z ^ 2) * ((23/500000) : ℝ) + (2*(7:ℝ)*e z ^ 6*d z ^ 1) * ((-3/250000) : ℝ) := by
  change (∑ l : Fin 8, (2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 8 0 : ℚ) : ℝ)) = _
  simp only [raw_4_8]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem b1_9 (z : ℝ) : bb1 z 4 9 =
  (2*(0:ℝ)*e z ^ 0*d z ^ 8) * ((-4859/250000) : ℝ) + (2*(1:ℝ)*e z ^ 0*d z ^ 7) * ((-1243/125000) : ℝ) + (2*(2:ℝ)*e z ^ 1*d z ^ 6) * ((2141/500000) : ℝ) + (2*(3:ℝ)*e z ^ 2*d z ^ 5) * ((-319/250000) : ℝ) + (2*(4:ℝ)*e z ^ 3*d z ^ 4) * ((341/1000000) : ℝ) + (2*(5:ℝ)*e z ^ 4*d z ^ 3) * ((-87/1000000) : ℝ) + (2*(6:ℝ)*e z ^ 5*d z ^ 2) * ((11/500000) : ℝ) + (2*(7:ℝ)*e z ^ 6*d z ^ 1) * ((-3/500000) : ℝ) := by
  change (∑ l : Fin 8, (2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 9 0 : ℚ) : ℝ)) = _
  simp only [raw_4_9]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

end Dense20FullCoeff1967

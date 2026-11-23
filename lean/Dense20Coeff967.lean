import Dense20Correction967
set_option autoImplicit false
open scoped BigOperators
namespace Dense20Coeff967
open Dense20967

theorem rational_cast_bridge (a b : ℚ) : ((a+b : ℚ) : ℝ) = (a:ℝ)+(b:ℝ) := Rat.cast_add a b

theorem raw1_0_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 0 []).getD 4 0 =
  ([ (4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_0_4 (z : ℝ) : aa1 z 0 4 = (e z ^ 0 * d z ^ 7) * (4141 / 500000 : ℝ) + (e z ^ 1 * d z ^ 6) * (3469 / 1000000 : ℝ) + (e z ^ 2 * d z ^ 5) * (-303 / 200000 : ℝ) + (e z ^ 3 * d z ^ 4) * (7 / 15625 : ℝ) + (e z ^ 4 * d z ^ 3) * (-59 / 500000 : ℝ) + (e z ^ 5 * d z ^ 2) * (3 / 100000 : ℝ) + (e z ^ 6 * d z ^ 1) * (-7 / 1000000 : ℝ) + (e z ^ 7 * d z ^ 0) * (1 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 0 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw1_0_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_1_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 1 []).getD 4 0 =
  ([ (4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_1_4 (z : ℝ) : aa1 z 1 4 = (e z ^ 0 * d z ^ 7) * (4141 / 500000 : ℝ) + (e z ^ 1 * d z ^ 6) * (3469 / 1000000 : ℝ) + (e z ^ 2 * d z ^ 5) * (-303 / 200000 : ℝ) + (e z ^ 3 * d z ^ 4) * (7 / 15625 : ℝ) + (e z ^ 4 * d z ^ 3) * (-59 / 500000 : ℝ) + (e z ^ 5 * d z ^ 2) * (3 / 100000 : ℝ) + (e z ^ 6 * d z ^ 1) * (-7 / 1000000 : ℝ) + (e z ^ 7 * d z ^ 0) * (1 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 1 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw1_1_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_2_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 2 []).getD 4 0 =
  ([ (-4859/250000), (-1243/125000), (2141/500000), (-319/250000), (341/1000000), (-87/1000000), (11/500000), (-3/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_2_4 (z : ℝ) : aa1 z 2 4 = (e z ^ 0 * d z ^ 7) * (-4859 / 250000 : ℝ) + (e z ^ 1 * d z ^ 6) * (-1243 / 125000 : ℝ) + (e z ^ 2 * d z ^ 5) * (2141 / 500000 : ℝ) + (e z ^ 3 * d z ^ 4) * (-319 / 250000 : ℝ) + (e z ^ 4 * d z ^ 3) * (341 / 1000000 : ℝ) + (e z ^ 5 * d z ^ 2) * (-87 / 1000000 : ℝ) + (e z ^ 6 * d z ^ 1) * (11 / 500000 : ℝ) + (e z ^ 7 * d z ^ 0) * (-3 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 2 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw1_2_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_3_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 3 []).getD 4 0 =
  ([ (20653/500000), (21171/1000000), (-9099/1000000), (2707/1000000), (-361/500000), (37/200000), (-23/500000), (3/250000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_3_4 (z : ℝ) : aa1 z 3 4 = (e z ^ 0 * d z ^ 7) * (20653 / 500000 : ℝ) + (e z ^ 1 * d z ^ 6) * (21171 / 1000000 : ℝ) + (e z ^ 2 * d z ^ 5) * (-9099 / 1000000 : ℝ) + (e z ^ 3 * d z ^ 4) * (2707 / 1000000 : ℝ) + (e z ^ 4 * d z ^ 3) * (-361 / 500000 : ℝ) + (e z ^ 5 * d z ^ 2) * (37 / 200000 : ℝ) + (e z ^ 6 * d z ^ 1) * (-23 / 500000 : ℝ) + (e z ^ 7 * d z ^ 0) * (3 / 250000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 3 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw1_3_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_4_0 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 0 0 =
  ([ (4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_4_0 (z : ℝ) : aa1 z 4 0 = (e z ^ 0 * d z ^ 7) * (4141 / 500000 : ℝ) + (e z ^ 1 * d z ^ 6) * (3469 / 1000000 : ℝ) + (e z ^ 2 * d z ^ 5) * (-303 / 200000 : ℝ) + (e z ^ 3 * d z ^ 4) * (7 / 15625 : ℝ) + (e z ^ 4 * d z ^ 3) * (-59 / 500000 : ℝ) + (e z ^ 5 * d z ^ 2) * (3 / 100000 : ℝ) + (e z ^ 6 * d z ^ 1) * (-7 / 1000000 : ℝ) + (e z ^ 7 * d z ^ 0) * (1 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 0 0 : ℚ) : ℝ)) = _
  simp only [raw1_4_0]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_4_1 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 1 0 =
  ([ (4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_4_1 (z : ℝ) : aa1 z 4 1 = (e z ^ 0 * d z ^ 7) * (4141 / 500000 : ℝ) + (e z ^ 1 * d z ^ 6) * (3469 / 1000000 : ℝ) + (e z ^ 2 * d z ^ 5) * (-303 / 200000 : ℝ) + (e z ^ 3 * d z ^ 4) * (7 / 15625 : ℝ) + (e z ^ 4 * d z ^ 3) * (-59 / 500000 : ℝ) + (e z ^ 5 * d z ^ 2) * (3 / 100000 : ℝ) + (e z ^ 6 * d z ^ 1) * (-7 / 1000000 : ℝ) + (e z ^ 7 * d z ^ 0) * (1 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 1 0 : ℚ) : ℝ)) = _
  simp only [raw1_4_1]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_4_2 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 2 0 =
  ([ (-4859/250000), (-1243/125000), (2141/500000), (-319/250000), (341/1000000), (-87/1000000), (11/500000), (-3/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_4_2 (z : ℝ) : aa1 z 4 2 = (e z ^ 0 * d z ^ 7) * (-4859 / 250000 : ℝ) + (e z ^ 1 * d z ^ 6) * (-1243 / 125000 : ℝ) + (e z ^ 2 * d z ^ 5) * (2141 / 500000 : ℝ) + (e z ^ 3 * d z ^ 4) * (-319 / 250000 : ℝ) + (e z ^ 4 * d z ^ 3) * (341 / 1000000 : ℝ) + (e z ^ 5 * d z ^ 2) * (-87 / 1000000 : ℝ) + (e z ^ 6 * d z ^ 1) * (11 / 500000 : ℝ) + (e z ^ 7 * d z ^ 0) * (-3 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 2 0 : ℚ) : ℝ)) = _
  simp only [raw1_4_2]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_4_3 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 3 0 =
  ([ (20653/500000), (21171/1000000), (-9099/1000000), (2707/1000000), (-361/500000), (37/200000), (-23/500000), (3/250000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_4_3 (z : ℝ) : aa1 z 4 3 = (e z ^ 0 * d z ^ 7) * (20653 / 500000 : ℝ) + (e z ^ 1 * d z ^ 6) * (21171 / 1000000 : ℝ) + (e z ^ 2 * d z ^ 5) * (-9099 / 1000000 : ℝ) + (e z ^ 3 * d z ^ 4) * (2707 / 1000000 : ℝ) + (e z ^ 4 * d z ^ 3) * (-361 / 500000 : ℝ) + (e z ^ 5 * d z ^ 2) * (37 / 200000 : ℝ) + (e z ^ 6 * d z ^ 1) * (-23 / 500000 : ℝ) + (e z ^ 7 * d z ^ 0) * (3 / 250000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 3 0 : ℚ) : ℝ)) = _
  simp only [raw1_4_3]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_4_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 4 0 =
  ([ (4859/250000), (1243/125000), (-2141/500000), (319/250000), (-341/1000000), (87/1000000), (-11/500000), (3/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_4_4 (z : ℝ) : aa1 z 4 4 = (e z ^ 0 * d z ^ 7) * (4859 / 250000 : ℝ) + (e z ^ 1 * d z ^ 6) * (1243 / 125000 : ℝ) + (e z ^ 2 * d z ^ 5) * (-2141 / 500000 : ℝ) + (e z ^ 3 * d z ^ 4) * (319 / 250000 : ℝ) + (e z ^ 4 * d z ^ 3) * (-341 / 1000000 : ℝ) + (e z ^ 5 * d z ^ 2) * (87 / 1000000 : ℝ) + (e z ^ 6 * d z ^ 1) * (-11 / 500000 : ℝ) + (e z ^ 7 * d z ^ 0) * (3 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw1_4_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_4_5 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 5 0 =
  ([ (4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_4_5 (z : ℝ) : aa1 z 4 5 = (e z ^ 0 * d z ^ 7) * (4141 / 500000 : ℝ) + (e z ^ 1 * d z ^ 6) * (3469 / 1000000 : ℝ) + (e z ^ 2 * d z ^ 5) * (-303 / 200000 : ℝ) + (e z ^ 3 * d z ^ 4) * (7 / 15625 : ℝ) + (e z ^ 4 * d z ^ 3) * (-59 / 500000 : ℝ) + (e z ^ 5 * d z ^ 2) * (3 / 100000 : ℝ) + (e z ^ 6 * d z ^ 1) * (-7 / 1000000 : ℝ) + (e z ^ 7 * d z ^ 0) * (1 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 5 0 : ℚ) : ℝ)) = _
  simp only [raw1_4_5]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_4_6 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 6 0 =
  ([ (-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_4_6 (z : ℝ) : aa1 z 4 6 = (e z ^ 0 * d z ^ 7) * (-4141 / 500000 : ℝ) + (e z ^ 1 * d z ^ 6) * (-3469 / 1000000 : ℝ) + (e z ^ 2 * d z ^ 5) * (303 / 200000 : ℝ) + (e z ^ 3 * d z ^ 4) * (-7 / 15625 : ℝ) + (e z ^ 4 * d z ^ 3) * (59 / 500000 : ℝ) + (e z ^ 5 * d z ^ 2) * (-3 / 100000 : ℝ) + (e z ^ 6 * d z ^ 1) * (7 / 1000000 : ℝ) + (e z ^ 7 * d z ^ 0) * (-1 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 6 0 : ℚ) : ℝ)) = _
  simp only [raw1_4_6]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_4_7 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 7 0 =
  ([ (-4859/250000), (-1243/125000), (2141/500000), (-319/250000), (341/1000000), (-87/1000000), (11/500000), (-3/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_4_7 (z : ℝ) : aa1 z 4 7 = (e z ^ 0 * d z ^ 7) * (-4859 / 250000 : ℝ) + (e z ^ 1 * d z ^ 6) * (-1243 / 125000 : ℝ) + (e z ^ 2 * d z ^ 5) * (2141 / 500000 : ℝ) + (e z ^ 3 * d z ^ 4) * (-319 / 250000 : ℝ) + (e z ^ 4 * d z ^ 3) * (341 / 1000000 : ℝ) + (e z ^ 5 * d z ^ 2) * (-87 / 1000000 : ℝ) + (e z ^ 6 * d z ^ 1) * (11 / 500000 : ℝ) + (e z ^ 7 * d z ^ 0) * (-3 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 7 0 : ℚ) : ℝ)) = _
  simp only [raw1_4_7]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_4_8 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 8 0 =
  ([ (-20653/500000), (-21171/1000000), (9099/1000000), (-2707/1000000), (361/500000), (-37/200000), (23/500000), (-3/250000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_4_8 (z : ℝ) : aa1 z 4 8 = (e z ^ 0 * d z ^ 7) * (-20653 / 500000 : ℝ) + (e z ^ 1 * d z ^ 6) * (-21171 / 1000000 : ℝ) + (e z ^ 2 * d z ^ 5) * (9099 / 1000000 : ℝ) + (e z ^ 3 * d z ^ 4) * (-2707 / 1000000 : ℝ) + (e z ^ 4 * d z ^ 3) * (361 / 500000 : ℝ) + (e z ^ 5 * d z ^ 2) * (-37 / 200000 : ℝ) + (e z ^ 6 * d z ^ 1) * (23 / 500000 : ℝ) + (e z ^ 7 * d z ^ 0) * (-3 / 250000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 8 0 : ℚ) : ℝ)) = _
  simp only [raw1_4_8]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_4_9 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 4 []).getD 9 0 =
  ([ (-4859/250000), (-1243/125000), (2141/500000), (-319/250000), (341/1000000), (-87/1000000), (11/500000), (-3/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_4_9 (z : ℝ) : aa1 z 4 9 = (e z ^ 0 * d z ^ 7) * (-4859 / 250000 : ℝ) + (e z ^ 1 * d z ^ 6) * (-1243 / 125000 : ℝ) + (e z ^ 2 * d z ^ 5) * (2141 / 500000 : ℝ) + (e z ^ 3 * d z ^ 4) * (-319 / 250000 : ℝ) + (e z ^ 4 * d z ^ 3) * (341 / 1000000 : ℝ) + (e z ^ 5 * d z ^ 2) * (-87 / 1000000 : ℝ) + (e z ^ 6 * d z ^ 1) * (11 / 500000 : ℝ) + (e z ^ 7 * d z ^ 0) * (-3 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 9 0 : ℚ) : ℝ)) = _
  simp only [raw1_4_9]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_5_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 5 []).getD 4 0 =
  ([ (4141/500000), (3469/1000000), (-303/200000), (7/15625), (-59/500000), (3/100000), (-7/1000000), (1/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_5_4 (z : ℝ) : aa1 z 5 4 = (e z ^ 0 * d z ^ 7) * (4141 / 500000 : ℝ) + (e z ^ 1 * d z ^ 6) * (3469 / 1000000 : ℝ) + (e z ^ 2 * d z ^ 5) * (-303 / 200000 : ℝ) + (e z ^ 3 * d z ^ 4) * (7 / 15625 : ℝ) + (e z ^ 4 * d z ^ 3) * (-59 / 500000 : ℝ) + (e z ^ 5 * d z ^ 2) * (3 / 100000 : ℝ) + (e z ^ 6 * d z ^ 1) * (-7 / 1000000 : ℝ) + (e z ^ 7 * d z ^ 0) * (1 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 5 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw1_5_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_6_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 6 []).getD 4 0 =
  ([ (-4141/500000), (-3469/1000000), (303/200000), (-7/15625), (59/500000), (-3/100000), (7/1000000), (-1/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_6_4 (z : ℝ) : aa1 z 6 4 = (e z ^ 0 * d z ^ 7) * (-4141 / 500000 : ℝ) + (e z ^ 1 * d z ^ 6) * (-3469 / 1000000 : ℝ) + (e z ^ 2 * d z ^ 5) * (303 / 200000 : ℝ) + (e z ^ 3 * d z ^ 4) * (-7 / 15625 : ℝ) + (e z ^ 4 * d z ^ 3) * (59 / 500000 : ℝ) + (e z ^ 5 * d z ^ 2) * (-3 / 100000 : ℝ) + (e z ^ 6 * d z ^ 1) * (7 / 1000000 : ℝ) + (e z ^ 7 * d z ^ 0) * (-1 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 6 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw1_6_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_7_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 7 []).getD 4 0 =
  ([ (-4859/250000), (-1243/125000), (2141/500000), (-319/250000), (341/1000000), (-87/1000000), (11/500000), (-3/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_7_4 (z : ℝ) : aa1 z 7 4 = (e z ^ 0 * d z ^ 7) * (-4859 / 250000 : ℝ) + (e z ^ 1 * d z ^ 6) * (-1243 / 125000 : ℝ) + (e z ^ 2 * d z ^ 5) * (2141 / 500000 : ℝ) + (e z ^ 3 * d z ^ 4) * (-319 / 250000 : ℝ) + (e z ^ 4 * d z ^ 3) * (341 / 1000000 : ℝ) + (e z ^ 5 * d z ^ 2) * (-87 / 1000000 : ℝ) + (e z ^ 6 * d z ^ 1) * (11 / 500000 : ℝ) + (e z ^ 7 * d z ^ 0) * (-3 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 7 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw1_7_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_8_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 8 []).getD 4 0 =
  ([ (-20653/500000), (-21171/1000000), (9099/1000000), (-2707/1000000), (361/500000), (-37/200000), (23/500000), (-3/250000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_8_4 (z : ℝ) : aa1 z 8 4 = (e z ^ 0 * d z ^ 7) * (-20653 / 500000 : ℝ) + (e z ^ 1 * d z ^ 6) * (-21171 / 1000000 : ℝ) + (e z ^ 2 * d z ^ 5) * (9099 / 1000000 : ℝ) + (e z ^ 3 * d z ^ 4) * (-2707 / 1000000 : ℝ) + (e z ^ 4 * d z ^ 3) * (361 / 500000 : ℝ) + (e z ^ 5 * d z ^ 2) * (-37 / 200000 : ℝ) + (e z ^ 6 * d z ^ 1) * (23 / 500000 : ℝ) + (e z ^ 7 * d z ^ 0) * (-3 / 250000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 8 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw1_8_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem raw1_9_4 (l : Fin 8) :
  (((raw 1).getD l.val []).getD 9 []).getD 4 0 =
  ([ (-4859/250000), (-1243/125000), (2141/500000), (-319/250000), (341/1000000), (-87/1000000), (11/500000), (-3/500000) ] : List ℚ).getD l.val 0 := by
  fin_cases l <;> rfl

theorem av_9_4 (z : ℝ) : aa1 z 9 4 = (e z ^ 0 * d z ^ 7) * (-4859 / 250000 : ℝ) + (e z ^ 1 * d z ^ 6) * (-1243 / 125000 : ℝ) + (e z ^ 2 * d z ^ 5) * (2141 / 500000 : ℝ) + (e z ^ 3 * d z ^ 4) * (-319 / 250000 : ℝ) + (e z ^ 4 * d z ^ 3) * (341 / 1000000 : ℝ) + (e z ^ 5 * d z ^ 2) * (-87 / 1000000 : ℝ) + (e z ^ 6 * d z ^ 1) * (11 / 500000 : ℝ) + (e z ^ 7 * d z ^ 0) * (-3 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (e z ^ l.val * d z ^ (7-l.val)) *
    (((((raw 1).getD l.val []).getD 9 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw1_9_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

theorem bv (z : ℝ) : bb1 z 4 4 = (2*(0:ℝ)*e z ^ 0*d z ^ 8) * (4859 / 250000 : ℝ) + (2*(1:ℝ)*e z ^ 0*d z ^ 7) * (1243 / 125000 : ℝ) + (2*(2:ℝ)*e z ^ 1*d z ^ 6) * (-2141 / 500000 : ℝ) + (2*(3:ℝ)*e z ^ 2*d z ^ 5) * (319 / 250000 : ℝ) + (2*(4:ℝ)*e z ^ 3*d z ^ 4) * (-341 / 1000000 : ℝ) + (2*(5:ℝ)*e z ^ 4*d z ^ 3) * (87 / 1000000 : ℝ) + (2*(6:ℝ)*e z ^ 5*d z ^ 2) * (-11 / 500000 : ℝ) + (2*(7:ℝ)*e z ^ 6*d z ^ 1) * (3 / 500000 : ℝ) := by
  change (∑ l : Fin 8, (2*(l.val:ℝ)*e z ^ (l.val-1)*d z ^ (8-l.val)) *
    (((((raw 1).getD l.val []).getD 4 []).getD 4 0 : ℚ) : ℝ)) = _
  simp only [raw1_4_4]
  norm_num [Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod]

end Dense20Coeff967

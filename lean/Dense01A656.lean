import Dense01Coefficients656
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557DenseRows01Polynomial275
noncomputable def apoly_0 (z : ℝ) : ℝ := 0
noncomputable def bpoly_0 (z : ℝ) : ℝ := 0
theorem scalarA_0 (z : ℝ) : (∑ l : Fin 8, ((e z) ^ l.val * (d z) ^ (7-l.val)) * (((![0, 0, 0, 0, 0, 0, 0, 0]) l : ℚ) : ℝ)) = apoly_0 z := by
  norm_num [Fin.sum_univ_succ, e, d, apoly_0] <;> ring
theorem scalarB_0 (z : ℝ) : (∑ l : Fin 8, (2 * (l.val : ℝ) * (e z) ^ (l.val-1) * (d z) ^ (8-l.val)) * (((![0, 0, 0, 0, 0, 0, 0, 0]) l : ℚ) : ℝ)) = bpoly_0 z := by
  norm_num [Fin.sum_univ_succ, e, d, bpoly_0] <;> ring
noncomputable def apoly_1 (z : ℝ) : ℝ := ((1523 / 1000000)) + ((3011 / 250000)) * z + ((-12171 / 1000000)) * z ^ 2 + ((13169 / 125000)) * z ^ 3 + ((-125953 / 1000000)) * z ^ 4 + ((90797 / 250000)) * z ^ 5 + ((-347303 / 1000000)) * z ^ 6 + ((34759 / 62500)) * z ^ 7 + ((-347303 / 1000000)) * z ^ 8 + ((90797 / 250000)) * z ^ 9 + ((-125953 / 1000000)) * z ^ 10 + ((13169 / 125000)) * z ^ 11 + ((-12171 / 1000000)) * z ^ 12 + ((3011 / 250000)) * z ^ 13 + ((1523 / 1000000)) * z ^ 14
noncomputable def bpoly_1 (z : ℝ) : ℝ := ((3011 / 500000)) + ((-1427 / 62500)) * z + ((45893 / 500000)) * z ^ 2 + ((-7017 / 31250)) * z ^ 3 + ((250031 / 500000)) * z ^ 4 + ((-50973 / 62500)) * z ^ 5 + ((570377 / 500000)) * z ^ 6 + ((-19183 / 15625)) * z ^ 7 + ((570377 / 500000)) * z ^ 8 + ((-50973 / 62500)) * z ^ 9 + ((250031 / 500000)) * z ^ 10 + ((-7017 / 31250)) * z ^ 11 + ((45893 / 500000)) * z ^ 12 + ((-1427 / 62500)) * z ^ 13 + ((3011 / 500000)) * z ^ 14
theorem scalarA_1 (z : ℝ) : (∑ l : Fin 8, ((e z) ^ l.val * (d z) ^ (7-l.val)) * (((![(3493 / 1000000), (19 / 15625), (-541 / 1000000), (79 / 500000), (-41 / 1000000), (1 / 100000), (-3 / 1000000), (1 / 1000000)]) l : ℚ) : ℝ)) = apoly_1 z := by
  norm_num [Fin.sum_univ_succ, e, d, apoly_1] <;> ring
theorem scalarB_1 (z : ℝ) : (∑ l : Fin 8, (2 * (l.val : ℝ) * (e z) ^ (l.val-1) * (d z) ^ (8-l.val)) * (((![(3493 / 1000000), (19 / 15625), (-541 / 1000000), (79 / 500000), (-41 / 1000000), (1 / 100000), (-3 / 1000000), (1 / 1000000)]) l : ℚ) : ℝ)) = bpoly_1 z := by
  norm_num [Fin.sum_univ_succ, e, d, bpoly_1] <;> ring
noncomputable def apoly_2 (z : ℝ) : ℝ := ((-2693 / 1000000)) + ((-8521 / 250000)) * z + ((45373 / 1000000)) * z ^ 2 + ((-37003 / 125000)) * z ^ 3 + ((15119 / 40000)) * z ^ 4 + ((-248519 / 250000)) * z ^ 5 + ((38969 / 40000)) * z ^ 6 + ((-18713 / 12500)) * z ^ 7 + ((38969 / 40000)) * z ^ 8 + ((-248519 / 250000)) * z ^ 9 + ((15119 / 40000)) * z ^ 10 + ((-37003 / 125000)) * z ^ 11 + ((45373 / 1000000)) * z ^ 12 + ((-8521 / 250000)) * z ^ 13 + ((-2693 / 1000000)) * z ^ 14
noncomputable def bpoly_2 (z : ℝ) : ℝ := ((-8521 / 500000)) + ((2007 / 31250)) * z + ((-128287 / 500000)) * z ^ 2 + ((1913 / 3125)) * z ^ 3 + ((-668061 / 500000)) * z ^ 4 + ((66521 / 31250)) * z ^ 5 + ((-1479739 / 500000)) * z ^ 6 + ((49398 / 15625)) * z ^ 7 + ((-1479739 / 500000)) * z ^ 8 + ((66521 / 31250)) * z ^ 9 + ((-668061 / 500000)) * z ^ 10 + ((1913 / 3125)) * z ^ 11 + ((-128287 / 500000)) * z ^ 12 + ((2007 / 31250)) * z ^ 13 + ((-8521 / 500000)) * z ^ 14
theorem scalarA_2 (z : ℝ) : (∑ l : Fin 8, ((e z) ^ l.val * (d z) ^ (7-l.val)) * (((![(-4141 / 500000), (-3469 / 1000000), (303 / 200000), (-7 / 15625), (59 / 500000), (-3 / 100000), (7 / 1000000), (-1 / 500000)]) l : ℚ) : ℝ)) = apoly_2 z := by
  norm_num [Fin.sum_univ_succ, e, d, apoly_2] <;> ring
theorem scalarB_2 (z : ℝ) : (∑ l : Fin 8, (2 * (l.val : ℝ) * (e z) ^ (l.val-1) * (d z) ^ (8-l.val)) * (((![(-4141 / 500000), (-3469 / 1000000), (303 / 200000), (-7 / 15625), (59 / 500000), (-3 / 100000), (7 / 1000000), (-1 / 500000)]) l : ℚ) : ℝ)) = bpoly_2 z := by
  norm_num [Fin.sum_univ_succ, e, d, bpoly_2] <;> ring
noncomputable def apoly_3 (z : ℝ) : ℝ := ((5721 / 1000000)) + ((9063 / 125000)) * z + ((-19277 / 200000)) * z ^ 2 + ((39349 / 62500)) * z ^ 3 + ((-803939 / 1000000)) * z ^ 4 + ((264329 / 125000)) * z ^ 5 + ((-2070069 / 1000000)) * z ^ 6 + ((19879 / 6250)) * z ^ 7 + ((-2070069 / 1000000)) * z ^ 8 + ((264329 / 125000)) * z ^ 9 + ((-803939 / 1000000)) * z ^ 10 + ((39349 / 62500)) * z ^ 11 + ((-19277 / 200000)) * z ^ 12 + ((9063 / 125000)) * z ^ 13 + ((5721 / 1000000)) * z ^ 14
noncomputable def bpoly_3 (z : ℝ) : ℝ := ((9063 / 250000)) + ((-8527 / 62500)) * z + ((136401 / 250000)) * z ^ 2 + ((-40701 / 31250)) * z ^ 3 + ((710643 / 250000)) * z ^ 4 + ((-282657 / 62500)) * z ^ 5 + ((1570709 / 250000)) * z ^ 6 + ((-104891 / 15625)) * z ^ 7 + ((1570709 / 250000)) * z ^ 8 + ((-282657 / 62500)) * z ^ 9 + ((710643 / 250000)) * z ^ 10 + ((-40701 / 31250)) * z ^ 11 + ((136401 / 250000)) * z ^ 12 + ((-8527 / 62500)) * z ^ 13 + ((9063 / 250000)) * z ^ 14
theorem scalarA_3 (z : ℝ) : (∑ l : Fin 8, ((e z) ^ l.val * (d z) ^ (7-l.val)) * (((![(8809 / 500000), (7391 / 1000000), (-3223 / 1000000), (19 / 20000), (-1 / 4000), (63 / 1000000), (-1 / 62500), (1 / 250000)]) l : ℚ) : ℝ)) = apoly_3 z := by
  norm_num [Fin.sum_univ_succ, e, d, apoly_3] <;> ring
theorem scalarB_3 (z : ℝ) : (∑ l : Fin 8, (2 * (l.val : ℝ) * (e z) ^ (l.val-1) * (d z) ^ (8-l.val)) * (((![(8809 / 500000), (7391 / 1000000), (-3223 / 1000000), (19 / 20000), (-1 / 4000), (63 / 1000000), (-1 / 62500), (1 / 250000)]) l : ℚ) : ℝ)) = bpoly_3 z := by
  norm_num [Fin.sum_univ_succ, e, d, bpoly_3] <;> ring
noncomputable def apoly_4 (z : ℝ) : ℝ := ((2693 / 1000000)) + ((8521 / 250000)) * z + ((-45373 / 1000000)) * z ^ 2 + ((37003 / 125000)) * z ^ 3 + ((-15119 / 40000)) * z ^ 4 + ((248519 / 250000)) * z ^ 5 + ((-38969 / 40000)) * z ^ 6 + ((18713 / 12500)) * z ^ 7 + ((-38969 / 40000)) * z ^ 8 + ((248519 / 250000)) * z ^ 9 + ((-15119 / 40000)) * z ^ 10 + ((37003 / 125000)) * z ^ 11 + ((-45373 / 1000000)) * z ^ 12 + ((8521 / 250000)) * z ^ 13 + ((2693 / 1000000)) * z ^ 14
noncomputable def bpoly_4 (z : ℝ) : ℝ := ((8521 / 500000)) + ((-2007 / 31250)) * z + ((128287 / 500000)) * z ^ 2 + ((-1913 / 3125)) * z ^ 3 + ((668061 / 500000)) * z ^ 4 + ((-66521 / 31250)) * z ^ 5 + ((1479739 / 500000)) * z ^ 6 + ((-49398 / 15625)) * z ^ 7 + ((1479739 / 500000)) * z ^ 8 + ((-66521 / 31250)) * z ^ 9 + ((668061 / 500000)) * z ^ 10 + ((-1913 / 3125)) * z ^ 11 + ((128287 / 500000)) * z ^ 12 + ((-2007 / 31250)) * z ^ 13 + ((8521 / 500000)) * z ^ 14
theorem scalarA_4 (z : ℝ) : (∑ l : Fin 8, ((e z) ^ l.val * (d z) ^ (7-l.val)) * (((![(4141 / 500000), (3469 / 1000000), (-303 / 200000), (7 / 15625), (-59 / 500000), (3 / 100000), (-7 / 1000000), (1 / 500000)]) l : ℚ) : ℝ)) = apoly_4 z := by
  norm_num [Fin.sum_univ_succ, e, d, apoly_4] <;> ring
theorem scalarB_4 (z : ℝ) : (∑ l : Fin 8, (2 * (l.val : ℝ) * (e z) ^ (l.val-1) * (d z) ^ (8-l.val)) * (((![(4141 / 500000), (3469 / 1000000), (-303 / 200000), (7 / 15625), (-59 / 500000), (3 / 100000), (-7 / 1000000), (1 / 500000)]) l : ℚ) : ℝ)) = bpoly_4 z := by
  norm_num [Fin.sum_univ_succ, e, d, bpoly_4] <;> ring
noncomputable def apoly_5 (z : ℝ) : ℝ := ((-1523 / 1000000)) + ((-3011 / 250000)) * z + ((12171 / 1000000)) * z ^ 2 + ((-13169 / 125000)) * z ^ 3 + ((125953 / 1000000)) * z ^ 4 + ((-90797 / 250000)) * z ^ 5 + ((347303 / 1000000)) * z ^ 6 + ((-34759 / 62500)) * z ^ 7 + ((347303 / 1000000)) * z ^ 8 + ((-90797 / 250000)) * z ^ 9 + ((125953 / 1000000)) * z ^ 10 + ((-13169 / 125000)) * z ^ 11 + ((12171 / 1000000)) * z ^ 12 + ((-3011 / 250000)) * z ^ 13 + ((-1523 / 1000000)) * z ^ 14
noncomputable def bpoly_5 (z : ℝ) : ℝ := ((-3011 / 500000)) + ((1427 / 62500)) * z + ((-45893 / 500000)) * z ^ 2 + ((7017 / 31250)) * z ^ 3 + ((-250031 / 500000)) * z ^ 4 + ((50973 / 62500)) * z ^ 5 + ((-570377 / 500000)) * z ^ 6 + ((19183 / 15625)) * z ^ 7 + ((-570377 / 500000)) * z ^ 8 + ((50973 / 62500)) * z ^ 9 + ((-250031 / 500000)) * z ^ 10 + ((7017 / 31250)) * z ^ 11 + ((-45893 / 500000)) * z ^ 12 + ((1427 / 62500)) * z ^ 13 + ((-3011 / 500000)) * z ^ 14
theorem scalarA_5 (z : ℝ) : (∑ l : Fin 8, ((e z) ^ l.val * (d z) ^ (7-l.val)) * (((![(-3493 / 1000000), (-19 / 15625), (541 / 1000000), (-79 / 500000), (41 / 1000000), (-1 / 100000), (3 / 1000000), (-1 / 1000000)]) l : ℚ) : ℝ)) = apoly_5 z := by
  norm_num [Fin.sum_univ_succ, e, d, apoly_5] <;> ring
theorem scalarB_5 (z : ℝ) : (∑ l : Fin 8, (2 * (l.val : ℝ) * (e z) ^ (l.val-1) * (d z) ^ (8-l.val)) * (((![(-3493 / 1000000), (-19 / 15625), (541 / 1000000), (-79 / 500000), (41 / 1000000), (-1 / 100000), (3 / 1000000), (-1 / 1000000)]) l : ℚ) : ℝ)) = bpoly_5 z := by
  norm_num [Fin.sum_univ_succ, e, d, bpoly_5] <;> ring
noncomputable def apoly_6 (z : ℝ) : ℝ := ((-5721 / 1000000)) + ((-9063 / 125000)) * z + ((19277 / 200000)) * z ^ 2 + ((-39349 / 62500)) * z ^ 3 + ((803939 / 1000000)) * z ^ 4 + ((-264329 / 125000)) * z ^ 5 + ((2070069 / 1000000)) * z ^ 6 + ((-19879 / 6250)) * z ^ 7 + ((2070069 / 1000000)) * z ^ 8 + ((-264329 / 125000)) * z ^ 9 + ((803939 / 1000000)) * z ^ 10 + ((-39349 / 62500)) * z ^ 11 + ((19277 / 200000)) * z ^ 12 + ((-9063 / 125000)) * z ^ 13 + ((-5721 / 1000000)) * z ^ 14
noncomputable def bpoly_6 (z : ℝ) : ℝ := ((-9063 / 250000)) + ((8527 / 62500)) * z + ((-136401 / 250000)) * z ^ 2 + ((40701 / 31250)) * z ^ 3 + ((-710643 / 250000)) * z ^ 4 + ((282657 / 62500)) * z ^ 5 + ((-1570709 / 250000)) * z ^ 6 + ((104891 / 15625)) * z ^ 7 + ((-1570709 / 250000)) * z ^ 8 + ((282657 / 62500)) * z ^ 9 + ((-710643 / 250000)) * z ^ 10 + ((40701 / 31250)) * z ^ 11 + ((-136401 / 250000)) * z ^ 12 + ((8527 / 62500)) * z ^ 13 + ((-9063 / 250000)) * z ^ 14
theorem scalarA_6 (z : ℝ) : (∑ l : Fin 8, ((e z) ^ l.val * (d z) ^ (7-l.val)) * (((![(-8809 / 500000), (-7391 / 1000000), (3223 / 1000000), (-19 / 20000), (1 / 4000), (-63 / 1000000), (1 / 62500), (-1 / 250000)]) l : ℚ) : ℝ)) = apoly_6 z := by
  norm_num [Fin.sum_univ_succ, e, d, apoly_6] <;> ring
theorem scalarB_6 (z : ℝ) : (∑ l : Fin 8, (2 * (l.val : ℝ) * (e z) ^ (l.val-1) * (d z) ^ (8-l.val)) * (((![(-8809 / 500000), (-7391 / 1000000), (3223 / 1000000), (-19 / 20000), (1 / 4000), (-63 / 1000000), (1 / 62500), (-1 / 250000)]) l : ℚ) : ℝ)) = bpoly_6 z := by
  norm_num [Fin.sum_univ_succ, e, d, bpoly_6] <;> ring
noncomputable def apoly_7 (z : ℝ) : ℝ := ((1739 / 500000)) + ((24309 / 250000)) * z + ((-79683 / 500000)) * z ^ 2 + ((106207 / 125000)) * z ^ 3 + ((-591209 / 500000)) * z ^ 4 + ((143839 / 50000)) * z ^ 5 + ((-1494111 / 500000)) * z ^ 6 + ((271689 / 62500)) * z ^ 7 + ((-1494111 / 500000)) * z ^ 8 + ((143839 / 50000)) * z ^ 9 + ((-591209 / 500000)) * z ^ 10 + ((106207 / 125000)) * z ^ 11 + ((-79683 / 500000)) * z ^ 12 + ((24309 / 250000)) * z ^ 13 + ((1739 / 500000)) * z ^ 14
noncomputable def bpoly_7 (z : ℝ) : ℝ := ((24309 / 500000)) + ((-5741 / 31250)) * z + ((369843 / 500000)) * z ^ 2 + ((-27751 / 15625)) * z ^ 3 + ((1950489 / 500000)) * z ^ 4 + ((-38983 / 6250)) * z ^ 5 + ((4344447 / 500000)) * z ^ 6 + ((-145154 / 15625)) * z ^ 7 + ((4344447 / 500000)) * z ^ 8 + ((-38983 / 6250)) * z ^ 9 + ((1950489 / 500000)) * z ^ 10 + ((-27751 / 15625)) * z ^ 11 + ((369843 / 500000)) * z ^ 12 + ((-5741 / 31250)) * z ^ 13 + ((24309 / 500000)) * z ^ 14
theorem scalarA_7 (z : ℝ) : (∑ l : Fin 8, ((e z) ^ l.val * (d z) ^ (7-l.val)) * (((![(4859 / 250000), (1243 / 125000), (-2141 / 500000), (319 / 250000), (-341 / 1000000), (87 / 1000000), (-11 / 500000), (3 / 500000)]) l : ℚ) : ℝ)) = apoly_7 z := by
  norm_num [Fin.sum_univ_succ, e, d, apoly_7] <;> ring
theorem scalarB_7 (z : ℝ) : (∑ l : Fin 8, (2 * (l.val : ℝ) * (e z) ^ (l.val-1) * (d z) ^ (8-l.val)) * (((![(4859 / 250000), (1243 / 125000), (-2141 / 500000), (319 / 250000), (-341 / 1000000), (87 / 1000000), (-11 / 500000), (3 / 500000)]) l : ℚ) : ℝ)) = bpoly_7 z := by
  norm_num [Fin.sum_univ_succ, e, d, bpoly_7] <;> ring
noncomputable def apoly_8 (z : ℝ) : ℝ := ((-1841 / 250000)) + ((-51663 / 250000)) * z + ((84489 / 250000)) * z ^ 2 + ((-225269 / 125000)) * z ^ 3 + ((624667 / 250000)) * z ^ 4 + ((-1519713 / 250000)) * z ^ 5 + ((1571789 / 250000)) * z ^ 6 + ((-572707 / 62500)) * z ^ 7 + ((1571789 / 250000)) * z ^ 8 + ((-1519713 / 250000)) * z ^ 9 + ((624667 / 250000)) * z ^ 10 + ((-225269 / 125000)) * z ^ 11 + ((84489 / 250000)) * z ^ 12 + ((-51663 / 250000)) * z ^ 13 + ((-1841 / 250000)) * z ^ 14
noncomputable def bpoly_8 (z : ℝ) : ℝ := ((-51663 / 500000)) + ((6086 / 15625)) * z + ((-783321 / 500000)) * z ^ 2 + ((58572 / 15625)) * z ^ 3 + ((-4105963 / 500000)) * z ^ 4 + ((204474 / 15625)) * z ^ 5 + ((-9106989 / 500000)) * z ^ 6 + ((303976 / 15625)) * z ^ 7 + ((-9106989 / 500000)) * z ^ 8 + ((204474 / 15625)) * z ^ 9 + ((-4105963 / 500000)) * z ^ 10 + ((58572 / 15625)) * z ^ 11 + ((-783321 / 500000)) * z ^ 12 + ((6086 / 15625)) * z ^ 13 + ((-51663 / 500000)) * z ^ 14
theorem scalarA_8 (z : ℝ) : (∑ l : Fin 8, ((e z) ^ l.val * (d z) ^ (7-l.val)) * (((![(-20653 / 500000), (-21171 / 1000000), (9099 / 1000000), (-2707 / 1000000), (361 / 500000), (-37 / 200000), (23 / 500000), (-3 / 250000)]) l : ℚ) : ℝ)) = apoly_8 z := by
  norm_num [Fin.sum_univ_succ, e, d, apoly_8] <;> ring
theorem scalarB_8 (z : ℝ) : (∑ l : Fin 8, (2 * (l.val : ℝ) * (e z) ^ (l.val-1) * (d z) ^ (8-l.val)) * (((![(-20653 / 500000), (-21171 / 1000000), (9099 / 1000000), (-2707 / 1000000), (361 / 500000), (-37 / 200000), (23 / 500000), (-3 / 250000)]) l : ℚ) : ℝ)) = bpoly_8 z := by
  norm_num [Fin.sum_univ_succ, e, d, bpoly_8] <;> ring
noncomputable def apoly_9 (z : ℝ) : ℝ := ((-1739 / 500000)) + ((-24309 / 250000)) * z + ((79683 / 500000)) * z ^ 2 + ((-106207 / 125000)) * z ^ 3 + ((591209 / 500000)) * z ^ 4 + ((-143839 / 50000)) * z ^ 5 + ((1494111 / 500000)) * z ^ 6 + ((-271689 / 62500)) * z ^ 7 + ((1494111 / 500000)) * z ^ 8 + ((-143839 / 50000)) * z ^ 9 + ((591209 / 500000)) * z ^ 10 + ((-106207 / 125000)) * z ^ 11 + ((79683 / 500000)) * z ^ 12 + ((-24309 / 250000)) * z ^ 13 + ((-1739 / 500000)) * z ^ 14
noncomputable def bpoly_9 (z : ℝ) : ℝ := ((-24309 / 500000)) + ((5741 / 31250)) * z + ((-369843 / 500000)) * z ^ 2 + ((27751 / 15625)) * z ^ 3 + ((-1950489 / 500000)) * z ^ 4 + ((38983 / 6250)) * z ^ 5 + ((-4344447 / 500000)) * z ^ 6 + ((145154 / 15625)) * z ^ 7 + ((-4344447 / 500000)) * z ^ 8 + ((38983 / 6250)) * z ^ 9 + ((-1950489 / 500000)) * z ^ 10 + ((27751 / 15625)) * z ^ 11 + ((-369843 / 500000)) * z ^ 12 + ((5741 / 31250)) * z ^ 13 + ((-24309 / 500000)) * z ^ 14
theorem scalarA_9 (z : ℝ) : (∑ l : Fin 8, ((e z) ^ l.val * (d z) ^ (7-l.val)) * (((![(-4859 / 250000), (-1243 / 125000), (2141 / 500000), (-319 / 250000), (341 / 1000000), (-87 / 1000000), (11 / 500000), (-3 / 500000)]) l : ℚ) : ℝ)) = apoly_9 z := by
  norm_num [Fin.sum_univ_succ, e, d, apoly_9] <;> ring
theorem scalarB_9 (z : ℝ) : (∑ l : Fin 8, (2 * (l.val : ℝ) * (e z) ^ (l.val-1) * (d z) ^ (8-l.val)) * (((![(-4859 / 250000), (-1243 / 125000), (2141 / 500000), (-319 / 250000), (341 / 1000000), (-87 / 1000000), (11 / 500000), (-3 / 500000)]) l : ℚ) : ℝ)) = bpoly_9 z := by
  norm_num [Fin.sum_univ_succ, e, d, bpoly_9] <;> ring
noncomputable def apoly_10 (z : ℝ) : ℝ := ((1841 / 250000)) + ((51663 / 250000)) * z + ((-84489 / 250000)) * z ^ 2 + ((225269 / 125000)) * z ^ 3 + ((-624667 / 250000)) * z ^ 4 + ((1519713 / 250000)) * z ^ 5 + ((-1571789 / 250000)) * z ^ 6 + ((572707 / 62500)) * z ^ 7 + ((-1571789 / 250000)) * z ^ 8 + ((1519713 / 250000)) * z ^ 9 + ((-624667 / 250000)) * z ^ 10 + ((225269 / 125000)) * z ^ 11 + ((-84489 / 250000)) * z ^ 12 + ((51663 / 250000)) * z ^ 13 + ((1841 / 250000)) * z ^ 14
noncomputable def bpoly_10 (z : ℝ) : ℝ := ((51663 / 500000)) + ((-6086 / 15625)) * z + ((783321 / 500000)) * z ^ 2 + ((-58572 / 15625)) * z ^ 3 + ((4105963 / 500000)) * z ^ 4 + ((-204474 / 15625)) * z ^ 5 + ((9106989 / 500000)) * z ^ 6 + ((-303976 / 15625)) * z ^ 7 + ((9106989 / 500000)) * z ^ 8 + ((-204474 / 15625)) * z ^ 9 + ((4105963 / 500000)) * z ^ 10 + ((-58572 / 15625)) * z ^ 11 + ((783321 / 500000)) * z ^ 12 + ((-6086 / 15625)) * z ^ 13 + ((51663 / 500000)) * z ^ 14
theorem scalarA_10 (z : ℝ) : (∑ l : Fin 8, ((e z) ^ l.val * (d z) ^ (7-l.val)) * (((![(20653 / 500000), (21171 / 1000000), (-9099 / 1000000), (2707 / 1000000), (-361 / 500000), (37 / 200000), (-23 / 500000), (3 / 250000)]) l : ℚ) : ℝ)) = apoly_10 z := by
  norm_num [Fin.sum_univ_succ, e, d, apoly_10] <;> ring
theorem scalarB_10 (z : ℝ) : (∑ l : Fin 8, (2 * (l.val : ℝ) * (e z) ^ (l.val-1) * (d z) ^ (8-l.val)) * (((![(20653 / 500000), (21171 / 1000000), (-9099 / 1000000), (2707 / 1000000), (-361 / 500000), (37 / 200000), (-23 / 500000), (3 / 250000)]) l : ℚ) : ℝ)) = bpoly_10 z := by
  norm_num [Fin.sum_univ_succ, e, d, bpoly_10] <;> ring
noncomputable def apoly_11 (z : ℝ) : ℝ := ((3119 / 200000)) + ((109803 / 250000)) * z + ((-716707 / 1000000)) * z ^ 2 + ((477889 / 125000)) * z ^ 3 + ((-5283849 / 1000000)) * z ^ 4 + ((3214277 / 250000)) * z ^ 5 + ((-13248383 / 1000000)) * z ^ 6 + ((1208727 / 62500)) * z ^ 7 + ((-13248383 / 1000000)) * z ^ 8 + ((3214277 / 250000)) * z ^ 9 + ((-5283849 / 1000000)) * z ^ 10 + ((477889 / 125000)) * z ^ 11 + ((-716707 / 1000000)) * z ^ 12 + ((109803 / 250000)) * z ^ 13 + ((3119 / 200000)) * z ^ 14
noncomputable def bpoly_11 (z : ℝ) : ℝ := ((109803 / 500000)) + ((-51617 / 62500)) * z + ((1659501 / 500000)) * z ^ 2 + ((-9899 / 1250)) * z ^ 3 + ((8657223 / 500000)) * z ^ 4 + ((-343907 / 12500)) * z ^ 5 + ((19130913 / 500000)) * z ^ 6 + ((-638101 / 15625)) * z ^ 7 + ((19130913 / 500000)) * z ^ 8 + ((-343907 / 12500)) * z ^ 9 + ((8657223 / 500000)) * z ^ 10 + ((-9899 / 1250)) * z ^ 11 + ((1659501 / 500000)) * z ^ 12 + ((-51617 / 62500)) * z ^ 13 + ((109803 / 500000)) * z ^ 14
theorem scalarA_11 (z : ℝ) : (∑ l : Fin 8, ((e z) ^ l.val * (d z) ^ (7-l.val)) * (((![(5487 / 62500), (1803 / 40000), (-19337 / 1000000), (359 / 62500), (-1529 / 1000000), (39 / 100000), (-49 / 500000), (3 / 125000)]) l : ℚ) : ℝ)) = apoly_11 z := by
  norm_num [Fin.sum_univ_succ, e, d, apoly_11] <;> ring
theorem scalarB_11 (z : ℝ) : (∑ l : Fin 8, (2 * (l.val : ℝ) * (e z) ^ (l.val-1) * (d z) ^ (8-l.val)) * (((![(5487 / 62500), (1803 / 40000), (-19337 / 1000000), (359 / 62500), (-1529 / 1000000), (39 / 100000), (-49 / 500000), (3 / 125000)]) l : ℚ) : ℝ)) = bpoly_11 z := by
  norm_num [Fin.sum_univ_succ, e, d, bpoly_11] <;> ring
noncomputable def apoly_12 (z : ℝ) : ℝ := ((-3119 / 200000)) + ((-109803 / 250000)) * z + ((716707 / 1000000)) * z ^ 2 + ((-477889 / 125000)) * z ^ 3 + ((5283849 / 1000000)) * z ^ 4 + ((-3214277 / 250000)) * z ^ 5 + ((13248383 / 1000000)) * z ^ 6 + ((-1208727 / 62500)) * z ^ 7 + ((13248383 / 1000000)) * z ^ 8 + ((-3214277 / 250000)) * z ^ 9 + ((5283849 / 1000000)) * z ^ 10 + ((-477889 / 125000)) * z ^ 11 + ((716707 / 1000000)) * z ^ 12 + ((-109803 / 250000)) * z ^ 13 + ((-3119 / 200000)) * z ^ 14
noncomputable def bpoly_12 (z : ℝ) : ℝ := ((-109803 / 500000)) + ((51617 / 62500)) * z + ((-1659501 / 500000)) * z ^ 2 + ((9899 / 1250)) * z ^ 3 + ((-8657223 / 500000)) * z ^ 4 + ((343907 / 12500)) * z ^ 5 + ((-19130913 / 500000)) * z ^ 6 + ((638101 / 15625)) * z ^ 7 + ((-19130913 / 500000)) * z ^ 8 + ((343907 / 12500)) * z ^ 9 + ((-8657223 / 500000)) * z ^ 10 + ((9899 / 1250)) * z ^ 11 + ((-1659501 / 500000)) * z ^ 12 + ((51617 / 62500)) * z ^ 13 + ((-109803 / 500000)) * z ^ 14
theorem scalarA_12 (z : ℝ) : (∑ l : Fin 8, ((e z) ^ l.val * (d z) ^ (7-l.val)) * (((![(-5487 / 62500), (-1803 / 40000), (19337 / 1000000), (-359 / 62500), (1529 / 1000000), (-39 / 100000), (49 / 500000), (-3 / 125000)]) l : ℚ) : ℝ)) = apoly_12 z := by
  norm_num [Fin.sum_univ_succ, e, d, apoly_12] <;> ring
theorem scalarB_12 (z : ℝ) : (∑ l : Fin 8, (2 * (l.val : ℝ) * (e z) ^ (l.val-1) * (d z) ^ (8-l.val)) * (((![(-5487 / 62500), (-1803 / 40000), (19337 / 1000000), (-359 / 62500), (1529 / 1000000), (-39 / 100000), (49 / 500000), (-3 / 125000)]) l : ℚ) : ℝ)) = bpoly_12 z := by
  norm_num [Fin.sum_univ_succ, e, d, bpoly_12] <;> ring
theorem a_at_1_0 (z : ℝ) : A48 z 1 0 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_0]
  exact scalarA_0 z
theorem a_at_1_1 (z : ℝ) : A48 z 1 1 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_1]
  exact scalarA_1 z
theorem a_at_1_2 (z : ℝ) : A48 z 1 2 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_2]
  exact scalarA_0 z
theorem a_at_1_3 (z : ℝ) : A48 z 1 3 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_3]
  exact scalarA_0 z
theorem a_at_1_4 (z : ℝ) : A48 z 1 4 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_4]
  exact scalarA_0 z
theorem a_at_1_5 (z : ℝ) : A48 z 1 5 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_5]
  exact scalarA_1 z
theorem a_at_1_6 (z : ℝ) : A48 z 1 6 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_6]
  exact scalarA_0 z
theorem a_at_1_7 (z : ℝ) : A48 z 1 7 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_7]
  exact scalarA_0 z
theorem a_at_1_8 (z : ℝ) : A48 z 1 8 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_8]
  exact scalarA_0 z
theorem a_at_1_9 (z : ℝ) : A48 z 1 9 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_9]
  exact scalarA_0 z
theorem a_at_1_10 (z : ℝ) : A48 z 1 10 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_10]
  exact scalarA_2 z
theorem a_at_1_11 (z : ℝ) : A48 z 1 11 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_11]
  exact scalarA_0 z
theorem a_at_1_12 (z : ℝ) : A48 z 1 12 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_12]
  exact scalarA_0 z
theorem a_at_1_13 (z : ℝ) : A48 z 1 13 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_13]
  exact scalarA_0 z
theorem a_at_1_14 (z : ℝ) : A48 z 1 14 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_14]
  exact scalarA_0 z
theorem a_at_1_15 (z : ℝ) : A48 z 1 15 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_15]
  exact scalarA_3 z
theorem a_at_1_16 (z : ℝ) : A48 z 1 16 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_16]
  exact scalarA_0 z
theorem a_at_1_17 (z : ℝ) : A48 z 1 17 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_17]
  exact scalarA_0 z
theorem a_at_1_18 (z : ℝ) : A48 z 1 18 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_18]
  exact scalarA_0 z
theorem a_at_1_19 (z : ℝ) : A48 z 1 19 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_19]
  exact scalarA_0 z
theorem a_at_1_20 (z : ℝ) : A48 z 1 20 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_20]
  exact scalarA_4 z
theorem a_at_1_21 (z : ℝ) : A48 z 1 21 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_21]
  exact scalarA_0 z
theorem a_at_1_22 (z : ℝ) : A48 z 1 22 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_22]
  exact scalarA_0 z
theorem a_at_1_23 (z : ℝ) : A48 z 1 23 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_23]
  exact scalarA_0 z
theorem a_at_1_24 (z : ℝ) : A48 z 1 24 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_24]
  exact scalarA_0 z
theorem a_at_1_25 (z : ℝ) : A48 z 1 25 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_25]
  exact scalarA_0 z
theorem a_at_1_26 (z : ℝ) : A48 z 1 26 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_26]
  exact scalarA_1 z
theorem a_at_1_27 (z : ℝ) : A48 z 1 27 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_27]
  exact scalarA_0 z
theorem a_at_1_28 (z : ℝ) : A48 z 1 28 = apoly_5 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_28]
  exact scalarA_5 z
theorem a_at_1_29 (z : ℝ) : A48 z 1 29 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_29]
  exact scalarA_0 z
theorem a_at_1_30 (z : ℝ) : A48 z 1 30 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_30]
  exact scalarA_0 z
theorem a_at_1_31 (z : ℝ) : A48 z 1 31 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_31]
  exact scalarA_0 z
theorem a_at_1_32 (z : ℝ) : A48 z 1 32 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_32]
  exact scalarA_0 z
theorem a_at_1_33 (z : ℝ) : A48 z 1 33 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_33]
  exact scalarA_0 z
theorem a_at_1_34 (z : ℝ) : A48 z 1 34 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_34]
  exact scalarA_0 z
theorem a_at_1_35 (z : ℝ) : A48 z 1 35 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_35]
  exact scalarA_2 z
theorem a_at_1_36 (z : ℝ) : A48 z 1 36 = apoly_6 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_36]
  exact scalarA_6 z
theorem a_at_1_37 (z : ℝ) : A48 z 1 37 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_37]
  exact scalarA_0 z
theorem a_at_1_38 (z : ℝ) : A48 z 1 38 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_38]
  exact scalarA_0 z
theorem a_at_1_39 (z : ℝ) : A48 z 1 39 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_39]
  exact scalarA_0 z
theorem a_at_1_40 (z : ℝ) : A48 z 1 40 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_40]
  exact scalarA_0 z
theorem a_at_1_41 (z : ℝ) : A48 z 1 41 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_41]
  exact scalarA_0 z
theorem a_at_1_42 (z : ℝ) : A48 z 1 42 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_42]
  exact scalarA_0 z
theorem a_at_1_43 (z : ℝ) : A48 z 1 43 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_43]
  exact scalarA_2 z
theorem a_at_1_44 (z : ℝ) : A48 z 1 44 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_44]
  exact scalarA_0 z
theorem a_at_1_45 (z : ℝ) : A48 z 1 45 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_45]
  exact scalarA_0 z
theorem a_at_1_46 (z : ℝ) : A48 z 1 46 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_46]
  exact scalarA_0 z
theorem a_at_1_47 (z : ℝ) : A48 z 1 47 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_47]
  exact scalarA_0 z
theorem a_at_2_2 (z : ℝ) : A48 z 2 2 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_2_2]
  exact scalarA_1 z
theorem a_at_2_4 (z : ℝ) : A48 z 2 4 = apoly_5 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_2_4]
  exact scalarA_5 z
theorem a_at_2_11 (z : ℝ) : A48 z 2 11 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_2_11]
  exact scalarA_2 z
theorem a_at_2_12 (z : ℝ) : A48 z 2 12 = apoly_6 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_2_12]
  exact scalarA_6 z
theorem a_at_2_19 (z : ℝ) : A48 z 2 19 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_2_19]
  exact scalarA_2 z
theorem a_at_2_25 (z : ℝ) : A48 z 2 25 = apoly_5 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_2_25]
  exact scalarA_5 z
theorem a_at_2_29 (z : ℝ) : A48 z 2 29 = apoly_5 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_2_29]
  exact scalarA_5 z
theorem a_at_2_34 (z : ℝ) : A48 z 2 34 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_2_34]
  exact scalarA_4 z
theorem a_at_2_39 (z : ℝ) : A48 z 2 39 = apoly_6 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_2_39]
  exact scalarA_6 z
theorem a_at_2_44 (z : ℝ) : A48 z 2 44 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_2_44]
  exact scalarA_2 z
theorem a_at_4_2 (z : ℝ) : A48 z 4 2 = apoly_5 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_4_2]
  exact scalarA_5 z
theorem a_at_4_4 (z : ℝ) : A48 z 4 4 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_4_4]
  exact scalarA_1 z
theorem a_at_4_11 (z : ℝ) : A48 z 4 11 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_4_11]
  exact scalarA_4 z
theorem a_at_4_12 (z : ℝ) : A48 z 4 12 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_4_12]
  exact scalarA_3 z
theorem a_at_4_19 (z : ℝ) : A48 z 4 19 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_4_19]
  exact scalarA_4 z
theorem a_at_4_25 (z : ℝ) : A48 z 4 25 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_4_25]
  exact scalarA_1 z
theorem a_at_4_29 (z : ℝ) : A48 z 4 29 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_4_29]
  exact scalarA_1 z
theorem a_at_4_34 (z : ℝ) : A48 z 4 34 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_4_34]
  exact scalarA_2 z
theorem a_at_4_39 (z : ℝ) : A48 z 4 39 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_4_39]
  exact scalarA_3 z
theorem a_at_4_44 (z : ℝ) : A48 z 4 44 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_4_44]
  exact scalarA_4 z
theorem a_at_5_1 (z : ℝ) : A48 z 5 1 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_5_1]
  exact scalarA_1 z
theorem a_at_5_5 (z : ℝ) : A48 z 5 5 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_5_5]
  exact scalarA_1 z
theorem a_at_5_10 (z : ℝ) : A48 z 5 10 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_5_10]
  exact scalarA_2 z
theorem a_at_5_15 (z : ℝ) : A48 z 5 15 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_5_15]
  exact scalarA_3 z
theorem a_at_5_20 (z : ℝ) : A48 z 5 20 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_5_20]
  exact scalarA_4 z
theorem a_at_5_26 (z : ℝ) : A48 z 5 26 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_5_26]
  exact scalarA_1 z
theorem a_at_5_28 (z : ℝ) : A48 z 5 28 = apoly_5 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_5_28]
  exact scalarA_5 z
theorem a_at_5_35 (z : ℝ) : A48 z 5 35 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_5_35]
  exact scalarA_2 z
theorem a_at_5_36 (z : ℝ) : A48 z 5 36 = apoly_6 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_5_36]
  exact scalarA_6 z
theorem a_at_5_43 (z : ℝ) : A48 z 5 43 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_5_43]
  exact scalarA_2 z
theorem a_at_10_1 (z : ℝ) : A48 z 10 1 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_10_1]
  exact scalarA_2 z
theorem a_at_10_5 (z : ℝ) : A48 z 10 5 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_10_5]
  exact scalarA_2 z
theorem a_at_10_10 (z : ℝ) : A48 z 10 10 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_10_10]
  exact scalarA_7 z
theorem a_at_10_15 (z : ℝ) : A48 z 10 15 = apoly_8 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_10_15]
  exact scalarA_8 z
theorem a_at_10_20 (z : ℝ) : A48 z 10 20 = apoly_9 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_10_20]
  exact scalarA_9 z
theorem a_at_10_26 (z : ℝ) : A48 z 10 26 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_10_26]
  exact scalarA_2 z
theorem a_at_10_28 (z : ℝ) : A48 z 10 28 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_10_28]
  exact scalarA_4 z
theorem a_at_10_35 (z : ℝ) : A48 z 10 35 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_10_35]
  exact scalarA_7 z
theorem a_at_10_36 (z : ℝ) : A48 z 10 36 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_10_36]
  exact scalarA_10 z
theorem a_at_10_43 (z : ℝ) : A48 z 10 43 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_10_43]
  exact scalarA_7 z
theorem a_at_11_2 (z : ℝ) : A48 z 11 2 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_11_2]
  exact scalarA_2 z
theorem a_at_11_4 (z : ℝ) : A48 z 11 4 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_11_4]
  exact scalarA_4 z
theorem a_at_11_11 (z : ℝ) : A48 z 11 11 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_11_11]
  exact scalarA_7 z
theorem a_at_11_12 (z : ℝ) : A48 z 11 12 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_11_12]
  exact scalarA_10 z
theorem a_at_11_19 (z : ℝ) : A48 z 11 19 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_11_19]
  exact scalarA_7 z
theorem a_at_11_25 (z : ℝ) : A48 z 11 25 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_11_25]
  exact scalarA_4 z
theorem a_at_11_29 (z : ℝ) : A48 z 11 29 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_11_29]
  exact scalarA_4 z
theorem a_at_11_34 (z : ℝ) : A48 z 11 34 = apoly_9 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_11_34]
  exact scalarA_9 z
theorem a_at_11_39 (z : ℝ) : A48 z 11 39 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_11_39]
  exact scalarA_10 z
theorem a_at_11_44 (z : ℝ) : A48 z 11 44 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_11_44]
  exact scalarA_7 z
theorem a_at_12_2 (z : ℝ) : A48 z 12 2 = apoly_6 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_12_2]
  exact scalarA_6 z
theorem a_at_12_4 (z : ℝ) : A48 z 12 4 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_12_4]
  exact scalarA_3 z
theorem a_at_12_11 (z : ℝ) : A48 z 12 11 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_12_11]
  exact scalarA_10 z
theorem a_at_12_12 (z : ℝ) : A48 z 12 12 = apoly_11 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_12_12]
  exact scalarA_11 z
theorem a_at_12_19 (z : ℝ) : A48 z 12 19 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_12_19]
  exact scalarA_10 z
theorem a_at_12_25 (z : ℝ) : A48 z 12 25 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_12_25]
  exact scalarA_3 z
theorem a_at_12_29 (z : ℝ) : A48 z 12 29 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_12_29]
  exact scalarA_3 z
theorem a_at_12_34 (z : ℝ) : A48 z 12 34 = apoly_8 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_12_34]
  exact scalarA_8 z
theorem a_at_12_39 (z : ℝ) : A48 z 12 39 = apoly_11 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_12_39]
  exact scalarA_11 z
theorem a_at_12_44 (z : ℝ) : A48 z 12 44 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_12_44]
  exact scalarA_10 z
theorem a_at_15_1 (z : ℝ) : A48 z 15 1 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_15_1]
  exact scalarA_3 z
theorem a_at_15_5 (z : ℝ) : A48 z 15 5 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_15_5]
  exact scalarA_3 z
theorem a_at_15_10 (z : ℝ) : A48 z 15 10 = apoly_8 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_15_10]
  exact scalarA_8 z
theorem a_at_15_15 (z : ℝ) : A48 z 15 15 = apoly_11 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_15_15]
  exact scalarA_11 z
theorem a_at_15_20 (z : ℝ) : A48 z 15 20 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_15_20]
  exact scalarA_10 z
theorem a_at_15_26 (z : ℝ) : A48 z 15 26 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_15_26]
  exact scalarA_3 z
theorem a_at_15_28 (z : ℝ) : A48 z 15 28 = apoly_6 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_15_28]
  exact scalarA_6 z
theorem a_at_15_35 (z : ℝ) : A48 z 15 35 = apoly_8 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_15_35]
  exact scalarA_8 z
theorem a_at_15_36 (z : ℝ) : A48 z 15 36 = apoly_12 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_15_36]
  exact scalarA_12 z
theorem a_at_15_43 (z : ℝ) : A48 z 15 43 = apoly_8 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_15_43]
  exact scalarA_8 z
theorem a_at_19_2 (z : ℝ) : A48 z 19 2 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_19_2]
  exact scalarA_2 z
theorem a_at_19_4 (z : ℝ) : A48 z 19 4 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_19_4]
  exact scalarA_4 z
theorem a_at_19_11 (z : ℝ) : A48 z 19 11 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_19_11]
  exact scalarA_7 z
theorem a_at_19_12 (z : ℝ) : A48 z 19 12 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_19_12]
  exact scalarA_10 z
theorem a_at_19_19 (z : ℝ) : A48 z 19 19 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_19_19]
  exact scalarA_7 z
theorem a_at_19_25 (z : ℝ) : A48 z 19 25 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_19_25]
  exact scalarA_4 z
theorem a_at_19_29 (z : ℝ) : A48 z 19 29 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_19_29]
  exact scalarA_4 z
theorem a_at_19_34 (z : ℝ) : A48 z 19 34 = apoly_9 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_19_34]
  exact scalarA_9 z
theorem a_at_19_39 (z : ℝ) : A48 z 19 39 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_19_39]
  exact scalarA_10 z
theorem a_at_19_44 (z : ℝ) : A48 z 19 44 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_19_44]
  exact scalarA_7 z
theorem a_at_20_1 (z : ℝ) : A48 z 20 1 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_20_1]
  exact scalarA_4 z
theorem a_at_20_5 (z : ℝ) : A48 z 20 5 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_20_5]
  exact scalarA_4 z
theorem a_at_20_10 (z : ℝ) : A48 z 20 10 = apoly_9 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_20_10]
  exact scalarA_9 z
theorem a_at_20_15 (z : ℝ) : A48 z 20 15 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_20_15]
  exact scalarA_10 z
theorem a_at_20_20 (z : ℝ) : A48 z 20 20 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_20_20]
  exact scalarA_7 z
theorem a_at_20_26 (z : ℝ) : A48 z 20 26 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_20_26]
  exact scalarA_4 z
theorem a_at_20_28 (z : ℝ) : A48 z 20 28 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_20_28]
  exact scalarA_2 z
theorem a_at_20_35 (z : ℝ) : A48 z 20 35 = apoly_9 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_20_35]
  exact scalarA_9 z
theorem a_at_20_36 (z : ℝ) : A48 z 20 36 = apoly_8 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_20_36]
  exact scalarA_8 z
theorem a_at_20_43 (z : ℝ) : A48 z 20 43 = apoly_9 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_20_43]
  exact scalarA_9 z
theorem a_at_25_0 (z : ℝ) : A48 z 25 0 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_0]
  exact scalarA_0 z
theorem a_at_25_1 (z : ℝ) : A48 z 25 1 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_1]
  exact scalarA_0 z
theorem a_at_25_2 (z : ℝ) : A48 z 25 2 = apoly_5 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_2]
  exact scalarA_5 z
theorem a_at_25_3 (z : ℝ) : A48 z 25 3 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_3]
  exact scalarA_0 z
theorem a_at_25_4 (z : ℝ) : A48 z 25 4 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_4]
  exact scalarA_1 z
theorem a_at_25_5 (z : ℝ) : A48 z 25 5 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_5]
  exact scalarA_0 z
theorem a_at_25_6 (z : ℝ) : A48 z 25 6 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_6]
  exact scalarA_0 z
theorem a_at_25_7 (z : ℝ) : A48 z 25 7 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_7]
  exact scalarA_0 z
theorem a_at_25_8 (z : ℝ) : A48 z 25 8 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_8]
  exact scalarA_0 z
theorem a_at_25_9 (z : ℝ) : A48 z 25 9 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_9]
  exact scalarA_0 z
theorem a_at_25_10 (z : ℝ) : A48 z 25 10 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_10]
  exact scalarA_0 z
theorem a_at_25_11 (z : ℝ) : A48 z 25 11 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_11]
  exact scalarA_4 z
theorem a_at_25_12 (z : ℝ) : A48 z 25 12 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_12]
  exact scalarA_3 z
theorem a_at_25_13 (z : ℝ) : A48 z 25 13 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_13]
  exact scalarA_0 z
theorem a_at_25_14 (z : ℝ) : A48 z 25 14 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_14]
  exact scalarA_0 z
theorem a_at_25_15 (z : ℝ) : A48 z 25 15 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_15]
  exact scalarA_0 z
theorem a_at_25_16 (z : ℝ) : A48 z 25 16 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_16]
  exact scalarA_0 z
theorem a_at_25_17 (z : ℝ) : A48 z 25 17 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_17]
  exact scalarA_0 z
theorem a_at_25_18 (z : ℝ) : A48 z 25 18 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_18]
  exact scalarA_0 z
theorem a_at_25_19 (z : ℝ) : A48 z 25 19 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_19]
  exact scalarA_4 z
theorem a_at_25_20 (z : ℝ) : A48 z 25 20 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_20]
  exact scalarA_0 z
theorem a_at_25_21 (z : ℝ) : A48 z 25 21 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_21]
  exact scalarA_0 z
theorem a_at_25_22 (z : ℝ) : A48 z 25 22 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_22]
  exact scalarA_0 z
theorem a_at_25_23 (z : ℝ) : A48 z 25 23 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_23]
  exact scalarA_0 z
theorem a_at_25_24 (z : ℝ) : A48 z 25 24 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_24]
  exact scalarA_0 z
theorem a_at_25_25 (z : ℝ) : A48 z 25 25 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_25]
  exact scalarA_1 z
theorem a_at_25_26 (z : ℝ) : A48 z 25 26 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_26]
  exact scalarA_0 z
theorem a_at_25_27 (z : ℝ) : A48 z 25 27 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_27]
  exact scalarA_0 z
theorem a_at_25_28 (z : ℝ) : A48 z 25 28 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_28]
  exact scalarA_0 z
theorem a_at_25_29 (z : ℝ) : A48 z 25 29 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_29]
  exact scalarA_1 z
theorem a_at_25_30 (z : ℝ) : A48 z 25 30 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_30]
  exact scalarA_0 z
theorem a_at_25_31 (z : ℝ) : A48 z 25 31 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_31]
  exact scalarA_0 z
theorem a_at_25_32 (z : ℝ) : A48 z 25 32 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_32]
  exact scalarA_0 z
theorem a_at_25_33 (z : ℝ) : A48 z 25 33 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_33]
  exact scalarA_0 z
theorem a_at_25_34 (z : ℝ) : A48 z 25 34 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_34]
  exact scalarA_2 z
theorem a_at_25_35 (z : ℝ) : A48 z 25 35 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_35]
  exact scalarA_0 z
theorem a_at_25_36 (z : ℝ) : A48 z 25 36 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_36]
  exact scalarA_0 z
theorem a_at_25_37 (z : ℝ) : A48 z 25 37 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_37]
  exact scalarA_0 z
theorem a_at_25_38 (z : ℝ) : A48 z 25 38 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_38]
  exact scalarA_0 z
theorem a_at_25_39 (z : ℝ) : A48 z 25 39 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_39]
  exact scalarA_3 z
theorem a_at_25_40 (z : ℝ) : A48 z 25 40 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_40]
  exact scalarA_0 z
theorem a_at_25_41 (z : ℝ) : A48 z 25 41 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_41]
  exact scalarA_0 z
theorem a_at_25_42 (z : ℝ) : A48 z 25 42 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_42]
  exact scalarA_0 z
theorem a_at_25_43 (z : ℝ) : A48 z 25 43 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_43]
  exact scalarA_0 z
theorem a_at_25_44 (z : ℝ) : A48 z 25 44 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_44]
  exact scalarA_4 z
theorem a_at_25_45 (z : ℝ) : A48 z 25 45 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_45]
  exact scalarA_0 z
theorem a_at_25_46 (z : ℝ) : A48 z 25 46 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_46]
  exact scalarA_0 z
theorem a_at_25_47 (z : ℝ) : A48 z 25 47 = apoly_0 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_47]
  exact scalarA_0 z
theorem a_at_26_1 (z : ℝ) : A48 z 26 1 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_26_1]
  exact scalarA_1 z
theorem a_at_26_5 (z : ℝ) : A48 z 26 5 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_26_5]
  exact scalarA_1 z
theorem a_at_26_10 (z : ℝ) : A48 z 26 10 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_26_10]
  exact scalarA_2 z
theorem a_at_26_15 (z : ℝ) : A48 z 26 15 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_26_15]
  exact scalarA_3 z
theorem a_at_26_20 (z : ℝ) : A48 z 26 20 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_26_20]
  exact scalarA_4 z
theorem a_at_26_26 (z : ℝ) : A48 z 26 26 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_26_26]
  exact scalarA_1 z
theorem a_at_26_28 (z : ℝ) : A48 z 26 28 = apoly_5 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_26_28]
  exact scalarA_5 z
theorem a_at_26_35 (z : ℝ) : A48 z 26 35 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_26_35]
  exact scalarA_2 z
theorem a_at_26_36 (z : ℝ) : A48 z 26 36 = apoly_6 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_26_36]
  exact scalarA_6 z
theorem a_at_26_43 (z : ℝ) : A48 z 26 43 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_26_43]
  exact scalarA_2 z
theorem a_at_28_1 (z : ℝ) : A48 z 28 1 = apoly_5 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_28_1]
  exact scalarA_5 z
theorem a_at_28_5 (z : ℝ) : A48 z 28 5 = apoly_5 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_28_5]
  exact scalarA_5 z
theorem a_at_28_10 (z : ℝ) : A48 z 28 10 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_28_10]
  exact scalarA_4 z
theorem a_at_28_15 (z : ℝ) : A48 z 28 15 = apoly_6 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_28_15]
  exact scalarA_6 z
theorem a_at_28_20 (z : ℝ) : A48 z 28 20 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_28_20]
  exact scalarA_2 z
theorem a_at_28_26 (z : ℝ) : A48 z 28 26 = apoly_5 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_28_26]
  exact scalarA_5 z
theorem a_at_28_28 (z : ℝ) : A48 z 28 28 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_28_28]
  exact scalarA_1 z
theorem a_at_28_35 (z : ℝ) : A48 z 28 35 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_28_35]
  exact scalarA_4 z
theorem a_at_28_36 (z : ℝ) : A48 z 28 36 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_28_36]
  exact scalarA_3 z
theorem a_at_28_43 (z : ℝ) : A48 z 28 43 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_28_43]
  exact scalarA_4 z
theorem a_at_29_2 (z : ℝ) : A48 z 29 2 = apoly_5 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_29_2]
  exact scalarA_5 z
theorem a_at_29_4 (z : ℝ) : A48 z 29 4 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_29_4]
  exact scalarA_1 z
theorem a_at_29_11 (z : ℝ) : A48 z 29 11 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_29_11]
  exact scalarA_4 z
theorem a_at_29_12 (z : ℝ) : A48 z 29 12 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_29_12]
  exact scalarA_3 z
theorem a_at_29_19 (z : ℝ) : A48 z 29 19 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_29_19]
  exact scalarA_4 z
theorem a_at_29_25 (z : ℝ) : A48 z 29 25 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_29_25]
  exact scalarA_1 z
theorem a_at_29_29 (z : ℝ) : A48 z 29 29 = apoly_1 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_29_29]
  exact scalarA_1 z
theorem a_at_29_34 (z : ℝ) : A48 z 29 34 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_29_34]
  exact scalarA_2 z
theorem a_at_29_39 (z : ℝ) : A48 z 29 39 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_29_39]
  exact scalarA_3 z
theorem a_at_29_44 (z : ℝ) : A48 z 29 44 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_29_44]
  exact scalarA_4 z
theorem a_at_34_2 (z : ℝ) : A48 z 34 2 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_34_2]
  exact scalarA_4 z
theorem a_at_34_4 (z : ℝ) : A48 z 34 4 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_34_4]
  exact scalarA_2 z
theorem a_at_34_11 (z : ℝ) : A48 z 34 11 = apoly_9 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_34_11]
  exact scalarA_9 z
theorem a_at_34_12 (z : ℝ) : A48 z 34 12 = apoly_8 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_34_12]
  exact scalarA_8 z
theorem a_at_34_19 (z : ℝ) : A48 z 34 19 = apoly_9 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_34_19]
  exact scalarA_9 z
theorem a_at_34_25 (z : ℝ) : A48 z 34 25 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_34_25]
  exact scalarA_2 z
theorem a_at_34_29 (z : ℝ) : A48 z 34 29 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_34_29]
  exact scalarA_2 z
theorem a_at_34_34 (z : ℝ) : A48 z 34 34 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_34_34]
  exact scalarA_7 z
theorem a_at_34_39 (z : ℝ) : A48 z 34 39 = apoly_8 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_34_39]
  exact scalarA_8 z
theorem a_at_34_44 (z : ℝ) : A48 z 34 44 = apoly_9 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_34_44]
  exact scalarA_9 z
theorem a_at_35_1 (z : ℝ) : A48 z 35 1 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_35_1]
  exact scalarA_2 z
theorem a_at_35_5 (z : ℝ) : A48 z 35 5 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_35_5]
  exact scalarA_2 z
theorem a_at_35_10 (z : ℝ) : A48 z 35 10 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_35_10]
  exact scalarA_7 z
theorem a_at_35_15 (z : ℝ) : A48 z 35 15 = apoly_8 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_35_15]
  exact scalarA_8 z
theorem a_at_35_20 (z : ℝ) : A48 z 35 20 = apoly_9 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_35_20]
  exact scalarA_9 z
theorem a_at_35_26 (z : ℝ) : A48 z 35 26 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_35_26]
  exact scalarA_2 z
theorem a_at_35_28 (z : ℝ) : A48 z 35 28 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_35_28]
  exact scalarA_4 z
theorem a_at_35_35 (z : ℝ) : A48 z 35 35 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_35_35]
  exact scalarA_7 z
theorem a_at_35_36 (z : ℝ) : A48 z 35 36 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_35_36]
  exact scalarA_10 z
theorem a_at_35_43 (z : ℝ) : A48 z 35 43 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_35_43]
  exact scalarA_7 z
theorem a_at_36_1 (z : ℝ) : A48 z 36 1 = apoly_6 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_36_1]
  exact scalarA_6 z
theorem a_at_36_5 (z : ℝ) : A48 z 36 5 = apoly_6 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_36_5]
  exact scalarA_6 z
theorem a_at_36_10 (z : ℝ) : A48 z 36 10 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_36_10]
  exact scalarA_10 z
theorem a_at_36_15 (z : ℝ) : A48 z 36 15 = apoly_12 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_36_15]
  exact scalarA_12 z
theorem a_at_36_20 (z : ℝ) : A48 z 36 20 = apoly_8 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_36_20]
  exact scalarA_8 z
theorem a_at_36_26 (z : ℝ) : A48 z 36 26 = apoly_6 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_36_26]
  exact scalarA_6 z
theorem a_at_36_28 (z : ℝ) : A48 z 36 28 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_36_28]
  exact scalarA_3 z
theorem a_at_36_35 (z : ℝ) : A48 z 36 35 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_36_35]
  exact scalarA_10 z
theorem a_at_36_36 (z : ℝ) : A48 z 36 36 = apoly_11 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_36_36]
  exact scalarA_11 z
theorem a_at_36_43 (z : ℝ) : A48 z 36 43 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_36_43]
  exact scalarA_10 z
theorem a_at_39_2 (z : ℝ) : A48 z 39 2 = apoly_6 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_39_2]
  exact scalarA_6 z
theorem a_at_39_4 (z : ℝ) : A48 z 39 4 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_39_4]
  exact scalarA_3 z
theorem a_at_39_11 (z : ℝ) : A48 z 39 11 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_39_11]
  exact scalarA_10 z
theorem a_at_39_12 (z : ℝ) : A48 z 39 12 = apoly_11 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_39_12]
  exact scalarA_11 z
theorem a_at_39_19 (z : ℝ) : A48 z 39 19 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_39_19]
  exact scalarA_10 z
theorem a_at_39_25 (z : ℝ) : A48 z 39 25 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_39_25]
  exact scalarA_3 z
theorem a_at_39_29 (z : ℝ) : A48 z 39 29 = apoly_3 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_39_29]
  exact scalarA_3 z
theorem a_at_39_34 (z : ℝ) : A48 z 39 34 = apoly_8 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_39_34]
  exact scalarA_8 z
theorem a_at_39_39 (z : ℝ) : A48 z 39 39 = apoly_11 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_39_39]
  exact scalarA_11 z
theorem a_at_39_44 (z : ℝ) : A48 z 39 44 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_39_44]
  exact scalarA_10 z
theorem a_at_43_1 (z : ℝ) : A48 z 43 1 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_43_1]
  exact scalarA_2 z
theorem a_at_43_5 (z : ℝ) : A48 z 43 5 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_43_5]
  exact scalarA_2 z
theorem a_at_43_10 (z : ℝ) : A48 z 43 10 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_43_10]
  exact scalarA_7 z
theorem a_at_43_15 (z : ℝ) : A48 z 43 15 = apoly_8 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_43_15]
  exact scalarA_8 z
theorem a_at_43_20 (z : ℝ) : A48 z 43 20 = apoly_9 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_43_20]
  exact scalarA_9 z
theorem a_at_43_26 (z : ℝ) : A48 z 43 26 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_43_26]
  exact scalarA_2 z
theorem a_at_43_28 (z : ℝ) : A48 z 43 28 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_43_28]
  exact scalarA_4 z
theorem a_at_43_35 (z : ℝ) : A48 z 43 35 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_43_35]
  exact scalarA_7 z
theorem a_at_43_36 (z : ℝ) : A48 z 43 36 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_43_36]
  exact scalarA_10 z
theorem a_at_43_43 (z : ℝ) : A48 z 43 43 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_43_43]
  exact scalarA_7 z
theorem a_at_44_2 (z : ℝ) : A48 z 44 2 = apoly_2 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_44_2]
  exact scalarA_2 z
theorem a_at_44_4 (z : ℝ) : A48 z 44 4 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_44_4]
  exact scalarA_4 z
theorem a_at_44_11 (z : ℝ) : A48 z 44 11 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_44_11]
  exact scalarA_7 z
theorem a_at_44_12 (z : ℝ) : A48 z 44 12 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_44_12]
  exact scalarA_10 z
theorem a_at_44_19 (z : ℝ) : A48 z 44 19 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_44_19]
  exact scalarA_7 z
theorem a_at_44_25 (z : ℝ) : A48 z 44 25 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_44_25]
  exact scalarA_4 z
theorem a_at_44_29 (z : ℝ) : A48 z 44 29 = apoly_4 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_44_29]
  exact scalarA_4 z
theorem a_at_44_34 (z : ℝ) : A48 z 44 34 = apoly_9 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_44_34]
  exact scalarA_9 z
theorem a_at_44_39 (z : ℝ) : A48 z 44 39 = apoly_10 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_44_39]
  exact scalarA_10 z
theorem a_at_44_44 (z : ℝ) : A48 z 44 44 = apoly_7 z := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_44_44]
  exact scalarA_7 z
theorem b_at_1_1 (z : ℝ) : B48 z 1 1 = bpoly_1 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_1]
  exact scalarB_1 z
theorem b_at_1_5 (z : ℝ) : B48 z 1 5 = bpoly_1 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_5]
  exact scalarB_1 z
theorem b_at_1_10 (z : ℝ) : B48 z 1 10 = bpoly_2 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_10]
  exact scalarB_2 z
theorem b_at_1_15 (z : ℝ) : B48 z 1 15 = bpoly_3 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_15]
  exact scalarB_3 z
theorem b_at_1_20 (z : ℝ) : B48 z 1 20 = bpoly_4 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_20]
  exact scalarB_4 z
theorem b_at_1_26 (z : ℝ) : B48 z 1 26 = bpoly_1 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_26]
  exact scalarB_1 z
theorem b_at_1_28 (z : ℝ) : B48 z 1 28 = bpoly_5 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_28]
  exact scalarB_5 z
theorem b_at_1_35 (z : ℝ) : B48 z 1 35 = bpoly_2 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_35]
  exact scalarB_2 z
theorem b_at_1_36 (z : ℝ) : B48 z 1 36 = bpoly_6 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_36]
  exact scalarB_6 z
theorem b_at_1_43 (z : ℝ) : B48 z 1 43 = bpoly_2 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_1_43]
  exact scalarB_2 z
theorem a_sparse_1 (z : ℝ) (c : Fin 48) : A48 z 1 c = (if c = 1 then apoly_1 z else 0) + (if c = 5 then apoly_1 z else 0) + (if c = 10 then apoly_2 z else 0) + (if c = 15 then apoly_3 z else 0) + (if c = 20 then apoly_4 z else 0) + (if c = 26 then apoly_1 z else 0) + (if c = 28 then apoly_5 z else 0) + (if c = 35 then apoly_2 z else 0) + (if c = 36 then apoly_6 z else 0) + (if c = 43 then apoly_2 z else 0) := by
  fin_cases c
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_0 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_1 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_2 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_3 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_4 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_5 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_6 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_7 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_8 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_9 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_10 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_11 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_12 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_13 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_14 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_15 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_16 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_17 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_18 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_19 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_20 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_21 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_22 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_23 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_24 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_25 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_26 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_27 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_28 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_29 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_30 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_31 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_32 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_33 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_34 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_35 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_36 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_37 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_38 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_39 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_40 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_41 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_42 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_43 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_44 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_45 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_46 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_1_47 z
theorem b_at_25_2 (z : ℝ) : B48 z 25 2 = bpoly_5 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_2]
  exact scalarB_5 z
theorem b_at_25_4 (z : ℝ) : B48 z 25 4 = bpoly_1 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_4]
  exact scalarB_1 z
theorem b_at_25_11 (z : ℝ) : B48 z 25 11 = bpoly_4 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_11]
  exact scalarB_4 z
theorem b_at_25_12 (z : ℝ) : B48 z 25 12 = bpoly_3 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_12]
  exact scalarB_3 z
theorem b_at_25_19 (z : ℝ) : B48 z 25 19 = bpoly_4 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_19]
  exact scalarB_4 z
theorem b_at_25_25 (z : ℝ) : B48 z 25 25 = bpoly_1 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_25]
  exact scalarB_1 z
theorem b_at_25_29 (z : ℝ) : B48 z 25 29 = bpoly_1 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_29]
  exact scalarB_1 z
theorem b_at_25_34 (z : ℝ) : B48 z 25 34 = bpoly_2 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_34]
  exact scalarB_2 z
theorem b_at_25_39 (z : ℝ) : B48 z 25 39 = bpoly_3 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_39]
  exact scalarB_3 z
theorem b_at_25_44 (z : ℝ) : B48 z 25 44 = bpoly_4 z := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_at_25_44]
  exact scalarB_4 z
theorem a_sparse_25 (z : ℝ) (c : Fin 48) : A48 z 25 c = (if c = 2 then apoly_5 z else 0) + (if c = 4 then apoly_1 z else 0) + (if c = 11 then apoly_4 z else 0) + (if c = 12 then apoly_3 z else 0) + (if c = 19 then apoly_4 z else 0) + (if c = 25 then apoly_1 z else 0) + (if c = 29 then apoly_1 z else 0) + (if c = 34 then apoly_2 z else 0) + (if c = 39 then apoly_3 z else 0) + (if c = 44 then apoly_4 z else 0) := by
  fin_cases c
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_0 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_1 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_2 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_3 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_4 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_5 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_6 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_7 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_8 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_9 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_10 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_11 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_12 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_13 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_14 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_15 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_16 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_17 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_18 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_19 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_20 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_21 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_22 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_23 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_24 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_25 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_26 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_27 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_28 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_29 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_30 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_31 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_32 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_33 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_34 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_35 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_36 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_37 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_38 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_39 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_40 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_41 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_42 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_43 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_44 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_45 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_46 z
  · norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    exact a_at_25_47 z

end CPhysUnit557DenseRows01Polynomial275

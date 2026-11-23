import C602LowerCoefficientData
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace C602LowerFinite
open C602LowerCoefficients C602RestrictedActions
noncomputable def H256 : Matrix (Fin 4) (Fin 4) (List ℤ) := ![![[161, 347, -5654, 18949, -25613, 9632, 6037, -2693, 920, -4535, 2449], [53, -2374, 10415, -13615, -1804, 19822, -15151, -7101, 16696, -6941], [28, -1282, 6819, -14214, 15674, -15318, 15357, -6451, -2937, 2324], []],
  ![[53, -2374, 10415, -13615, -1804, 19822, -15151, -7101, 16696, -6941], [-175, 1244, -3679, 4480, 7229, -11246, -9896, 9201, 2883], [-164, 575, 1579, -3270, -2975, 10593, -5524, -6213, 5607], []],
  ![[28, -1282, 6819, -14214, 15674, -15318, 15357, -6451, -2937, 2324], [-164, 575, 1579, -3270, -2975, 10593, -5524, -6213, 5607], [-11, 289, -28, -3768, 5900, -2652, 5554, -11911, 6562], []],
  ![[], [], [], [259, -616, 295, 220, -257, -494, -352, 109, 773]]]
noncomputable def HP256 : Matrix (Fin 4) (Fin 4) (List ℤ) := ![![[347, -11308, 56847, -102452, 48160, 36222, -18851, 7360, -40815, 24490], [-2374, 20830, -40845, -7216, 99110, -90906, -49707, 133568, -62469], [-1282, 13638, -42642, 62696, -76590, 92142, -45157, -23496, 20916], []],
  ![[-2374, 20830, -40845, -7216, 99110, -90906, -49707, 133568, -62469], [1244, -7358, 13440, 28916, -56230, -59376, 64407, 23064], [575, 3158, -9810, -11900, 52965, -33144, -43491, 44856], []],
  ![[-1282, 13638, -42642, 62696, -76590, 92142, -45157, -23496, 20916], [575, 3158, -9810, -11900, 52965, -33144, -43491, 44856], [289, -56, -11304, 23600, -13260, 33324, -83377, 52496], []],
  ![[], [], [], [-616, 590, 660, -1028, -2470, -2112, 763, 6184]]]
noncomputable def bP : List ℤ := [1, 0, -1]
noncomputable def rP : List ℤ := [1, 0, 1]
noncomputable def kP : List ℤ := [3, 0, 10, 0, 3]
noncomputable def dP : List ℤ := [0, 6, 0, 26, 0, 26, 0, 6]
noncomputable def dpP : List ℤ := [6, 0, 78, 0, 130, 0, 42]
noncomputable def potP : List ℤ := [18, 0, 138, 0, 284, 0, -106, 0, -668, 0, -106, 0, 284, 0, 138, 0, 18]
noncomputable def gP : List ℤ := [0, 0, 9, 0, 78, 0, 247, 0, 356, 0, 247, 0, 78, 0, 9]
noncomputable def hP : List ℤ := [9, 0, 69, 0, 169, 0, 109, 0, -109, 0, -169, 0, -69, 0, -9]
noncomputable def Num (i j : Fin 4) : List ℤ :=
  B557.psub (B557.psub (B557.psub (B557.psub
    (B557.psc 12800 (pmm NC.transpose NC i j))
    (B557.psc 12800 (B557.pmul bP (B557.psub
      (B557.pmul dP (pmm (pc CI).transpose XPC i j))
      (B557.pmul dpP (pmm (pc CI).transpose XC i j))))))
    (B557.psc 256 (B557.pmul potP (pmm (pc CI).transpose (pc CI) i j))))
    (B557.psc 512 (B557.pmul gP (pmm (pc A9).transpose (pc A9) i j))))
    (B557.psc 400 (B557.pmul hP (B557.psub
      (B557.pmul [0,1] (HP256 i j)) (H256 i j))))
noncomputable def dEntry (i : Fin 4) : List ℤ := if i = 0 then [1] else [1,-1]
theorem decode_0_0 : B557.pget BZB.P_zbg7 4 4 = [93537, 187074, 1626678, -5460768, 15534192, -37513698, 59775433, -65879736, 93623658, 23109752, 2549392, 111122832, -160979472, 29339624, -143397338, -33147000, 28360125, -2275450, 89140050, 8068800, 38021400, 1755450, 4959225] := by decide +kernel
theorem clear_0_0 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 4 4)) (B557.pmul (B557.pmul (dEntry 0) (dEntry 0)) (Num 0 0))) = true := by decide +kernel
theorem decode_0_1 : B557.pget BZB.P_zbg7 4 5 = [11925, 11925, -2240025, 6344325, -10179925, 16494425, -983950, -18037850, 80683725, -89201975, 72163350, 60155550, -198032025, 251230575, -278589750, 44642750, 36061750, -164617350, 197271775, -92989575, 91569750, -13802400, 12493800] := by decide +kernel
theorem clear_0_1 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 4 5)) (B557.pmul (B557.pmul (dEntry 0) (dEntry 1)) (Num 0 1))) = true := by decide +kernel
theorem decode_0_2 : B557.pget BZB.P_zbg7 4 6 = [6300, 6300, -1479675, 4916625, -17307800, 45516700, -81606850, 152904500, -192249875, 206675275, -191948550, 29013000, 63532575, -196619275, 279067550, -184982000, 166058575, -58901575, -2729275, -4732125, -22919775, 442575, -4183200] := by decide +kernel
theorem clear_0_2 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 4 6)) (B557.pmul (B557.pmul (dEntry 0) (dEntry 2)) (Num 0 2))) = true := by decide +kernel
theorem decode_0_3 : B557.pget BZB.P_zbg7 4 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem clear_0_3 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 4 7)) (B557.pmul (B557.pmul (dEntry 0) (dEntry 3)) (Num 0 3))) = true := by decide +kernel
theorem decode_1_0 : B557.pget BZB.P_zbg7 5 4 = [11925, 11925, -2240025, 6344325, -10179925, 16494425, -983950, -18037850, 80683725, -89201975, 72163350, 60155550, -198032025, 251230575, -278589750, 44642750, 36061750, -164617350, 197271775, -92989575, 91569750, -13802400, 12493800] := by decide +kernel
theorem clear_1_0 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 5 4)) (B557.pmul (B557.pmul (dEntry 1) (dEntry 0)) (Num 1 0))) = true := by decide +kernel
theorem decode_1_1 : B557.pget BZB.P_zbg7 5 5 = [190449, 0, 1728780, -2016000, 10029469, -5334600, -5823615, 27320050, -6603710, 70411050, 111244360, -86247950, 102725594, -235161750, -103302670, -24165050, -117247651, 157663950, 4791300, 85108950, 23679225, 12421350, 4540725] := by decide +kernel
theorem clear_1_1 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 5 5)) (B557.pmul (B557.pmul (dEntry 1) (dEntry 1)) (Num 1 1))) = true := by decide +kernel
theorem decode_1_2 : B557.pget BZB.P_zbg7 5 6 = [78300, 0, 744225, 1471500, -4634150, 1747800, 13109550, -37072650, 78886525, -96895650, 76923875, 24214350, -111154575, 189414750, -215783075, 66157650, -24666125, -85879350, 116174400, -54770850, 61490025, -8387550, 8831025] := by decide +kernel
theorem clear_1_2 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 5 6)) (B557.pmul (B557.pmul (dEntry 1) (dEntry 2)) (Num 1 2))) = true := by decide +kernel
theorem decode_1_3 : B557.pget BZB.P_zbg7 5 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem clear_1_3 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 5 7)) (B557.pmul (B557.pmul (dEntry 1) (dEntry 3)) (Num 1 3))) = true := by decide +kernel
theorem decode_2_0 : B557.pget BZB.P_zbg7 6 4 = [6300, 6300, -1479675, 4916625, -17307800, 45516700, -81606850, 152904500, -192249875, 206675275, -191948550, 29013000, 63532575, -196619275, 279067550, -184982000, 166058575, -58901575, -2729275, -4732125, -22919775, 442575, -4183200] := by decide +kernel
theorem clear_2_0 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 6 4)) (B557.pmul (B557.pmul (dEntry 2) (dEntry 0)) (Num 2 0))) = true := by decide +kernel
theorem decode_2_1 : B557.pget BZB.P_zbg7 6 5 = [78300, 0, 744225, 1471500, -4634150, 1747800, 13109550, -37072650, 78886525, -96895650, 76923875, 24214350, -111154575, 189414750, -215783075, 66157650, -24666125, -85879350, 116174400, -54770850, 61490025, -8387550, 8831025] := by decide +kernel
theorem clear_2_1 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 6 5)) (B557.pmul (B557.pmul (dEntry 2) (dEntry 1)) (Num 2 1))) = true := by decide +kernel
theorem decode_2_2 : B557.pget BZB.P_zbg7 6 6 = [54837, 0, -102435, 1695600, -2632003, 15386400, -33307945, 66218250, -129339905, 188633250, -241442245, 310315050, -220262553, 133998450, 25150015, -252563250, 273081912, -321938250, 245956900, -125665650, 85484400, -16079850, 10335150] := by decide +kernel
theorem clear_2_2 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 6 6)) (B557.pmul (B557.pmul (dEntry 2) (dEntry 2)) (Num 2 2))) = true := by decide +kernel
theorem decode_2_3 : B557.pget BZB.P_zbg7 6 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem clear_2_3 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 6 7)) (B557.pmul (B557.pmul (dEntry 2) (dEntry 3)) (Num 2 3))) = true := by decide +kernel
theorem decode_3_0 : B557.pget BZB.P_zbg7 7 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem clear_3_0 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 7 4)) (B557.pmul (B557.pmul (dEntry 3) (dEntry 0)) (Num 3 0))) = true := by decide +kernel
theorem decode_3_1 : B557.pget BZB.P_zbg7 7 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem clear_3_1 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 7 5)) (B557.pmul (B557.pmul (dEntry 3) (dEntry 1)) (Num 3 1))) = true := by decide +kernel
theorem decode_3_2 : B557.pget BZB.P_zbg7 7 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem clear_3_2 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 7 6)) (B557.pmul (B557.pmul (dEntry 3) (dEntry 2)) (Num 3 2))) = true := by decide +kernel
theorem decode_3_3 : B557.pget BZB.P_zbg7 7 7 = [172899, 0, 1806768, -99000, 12458715, -314400, 25812639, 1402450, 31639182, 6021450, 24539864, 3820450, -7667010, -5307750, -20921482, -5807450, 6159999, -546450, 19652000, 683550, 8937975, 147150, 1217475] := by decide +kernel
theorem clear_3_3 : B557.allZero (B557.psub (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 7 7)) (B557.pmul (B557.pmul (dEntry 3) (dEntry 3)) (Num 3 3))) = true := by decide +kernel
theorem clear_all (i j : Fin 4) : B557.allZero (B557.psub
  (B557.pmul [16,-32,16] (B557.pget BZB.P_zbg7 (4+i.val) (4+j.val)))
  (B557.pmul (B557.pmul (dEntry i) (dEntry j)) (Num i j))) = true := by
  fin_cases i <;> fin_cases j
  exacts [clear_0_0, clear_0_1, clear_0_2, clear_0_3, clear_1_0, clear_1_1, clear_1_2, clear_1_3, clear_2_0, clear_2_1, clear_2_2, clear_2_3, clear_3_0, clear_3_1, clear_3_2, clear_3_3]
theorem cleared_evaluation (t : ℝ) (i j : Fin 4) :
  16 * (1-t)^2 * B557.pev (B557.pget BZB.P_zbg7 (4+i.val) (4+j.val)) t =
  B557.pev (dEntry i) t * B557.pev (dEntry j) t * evalMat Num t i j := by
  have h := B557.pev_allZero _ (clear_all i j) t
  simp only [B557.pev_psub, B557.pev_pmul, sub_eq_zero, B557.pev_cons, B557.pev_nil, evalMat] at h ⊢
  convert h using 1 <;> ring
end C602LowerFinite

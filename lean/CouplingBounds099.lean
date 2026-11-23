/- Packet 099 lane A -- absolute row/column sum bounds for the ACTUAL `S096` block.

The bound is proved for `KWPhysK2096.S096`, the actual definition
`-X' + Y - Yᵀ + Z` with the actual derivative.  `S096` is replaced by the frozen
sparse table only through the ACCEPTED supplier
`KWSAll098.S096_eq_Stab097098`, never by redefinition.  Row sums and column sums
are established independently; skewness of the table is never assumed. -/
import SRowsA099
import SColsA099

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWCoupB099

open KWPhysK2096 KWSparse097

theorem S_row_abs_le {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (i : Fin 24) :
    ∑ j : Fin 24, |KWPhysK2096.S096 h i j| ≤ 2 + 2 / KWPhysK2096.p096 h := by
  have hpp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hspos : 0 < sq096 h := Real.sqrt_pos.mpr hpp
  have hsq : (sq096 h) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpp.le
  have hp : p096 h = (sq096 h) ^ 2 := hsq.symm
  have hsum : ∑ j : Fin 24, |S096 h i j|
      = ∑ j : Fin 24, |Stab097N i.val j.val h (sq096 h)| :=
    Finset.sum_congr rfl (fun j _ => by rw [KWSAll098.S096_eq_Stab097098 h0 h1]; rfl)
  rw [hsum, hp]
  fin_cases i
  · exact srow0 h (sq096 h) hspos hsq
  · exact srow1 h (sq096 h) hspos hsq
  · exact srow2 h (sq096 h) hspos hsq
  · exact srow3 h (sq096 h) hspos hsq
  · exact srow4 h (sq096 h) hspos hsq
  · exact srow5 h (sq096 h) hspos hsq
  · exact srow6 h (sq096 h) hspos hsq
  · exact srow7 h (sq096 h) hspos hsq
  · exact srow8 h (sq096 h) hspos hsq
  · exact srow9 h (sq096 h) hspos hsq
  · exact srow10 h (sq096 h) hspos hsq
  · exact srow11 h (sq096 h) hspos hsq
  · exact srow12 h (sq096 h) hspos hsq
  · exact srow13 h (sq096 h) hspos hsq
  · exact srow14 h (sq096 h) hspos hsq
  · exact srow15 h (sq096 h) hspos hsq
  · exact srow16 h (sq096 h) hspos hsq
  · exact srow17 h (sq096 h) hspos hsq
  · exact srow18 h (sq096 h) hspos hsq
  · exact srow19 h (sq096 h) hspos hsq
  · exact srow20 h (sq096 h) hspos hsq
  · exact srow21 h (sq096 h) hspos hsq
  · exact srow22 h (sq096 h) hspos hsq
  · exact srow23 h (sq096 h) hspos hsq

theorem S_col_abs_le {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (j : Fin 24) :
    ∑ i : Fin 24, |KWPhysK2096.S096 h i j| ≤ 2 + 2 / KWPhysK2096.p096 h := by
  have hpp : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hspos : 0 < sq096 h := Real.sqrt_pos.mpr hpp
  have hsq : (sq096 h) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpp.le
  have hp : p096 h = (sq096 h) ^ 2 := hsq.symm
  have hsum : ∑ i : Fin 24, |S096 h i j|
      = ∑ i : Fin 24, |Stab097N i.val j.val h (sq096 h)| :=
    Finset.sum_congr rfl (fun i _ => by rw [KWSAll098.S096_eq_Stab097098 h0 h1]; rfl)
  rw [hsum, hp]
  fin_cases j
  · exact scol0 h (sq096 h) hspos hsq
  · exact scol1 h (sq096 h) hspos hsq
  · exact scol2 h (sq096 h) hspos hsq
  · exact scol3 h (sq096 h) hspos hsq
  · exact scol4 h (sq096 h) hspos hsq
  · exact scol5 h (sq096 h) hspos hsq
  · exact scol6 h (sq096 h) hspos hsq
  · exact scol7 h (sq096 h) hspos hsq
  · exact scol8 h (sq096 h) hspos hsq
  · exact scol9 h (sq096 h) hspos hsq
  · exact scol10 h (sq096 h) hspos hsq
  · exact scol11 h (sq096 h) hspos hsq
  · exact scol12 h (sq096 h) hspos hsq
  · exact scol13 h (sq096 h) hspos hsq
  · exact scol14 h (sq096 h) hspos hsq
  · exact scol15 h (sq096 h) hspos hsq
  · exact scol16 h (sq096 h) hspos hsq
  · exact scol17 h (sq096 h) hspos hsq
  · exact scol18 h (sq096 h) hspos hsq
  · exact scol19 h (sq096 h) hspos hsq
  · exact scol20 h (sq096 h) hspos hsq
  · exact scol21 h (sq096 h) hspos hsq
  · exact scol22 h (sq096 h) hspos hsq
  · exact scol23 h (sq096 h) hspos hsq

end KWCoupB099

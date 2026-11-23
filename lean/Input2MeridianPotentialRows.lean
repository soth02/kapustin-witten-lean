import Input2PhysicalTwoGap
set_option autoImplicit false
noncomputable section
open KWSzaHtail258 Input2ChargeOnePotentialClifford269 KWPairPrincipal314
namespace Input2ConeComparison

noncomputable def potentialRow0 (r g h : ℝ) (w : Rows) : Fin 3 → ℂ := ![-(0) * w 5 1 + ((h:ℂ)*r) * w 5 2 - ((h:ℂ)*r) * w 6 1 - (0) * w 6 2,
        -(0:ℂ) * w 1 2 + (r:ℂ) * w 2 2 - (g:ℂ) * w 4 2 + (0) * w 5 0 + ((h:ℂ)*r) * w 6 0,
        (0:ℂ) * w 1 1 - (r:ℂ) * w 2 1 + (g:ℂ) * w 4 1 - ((h:ℂ)*r) * w 5 0 + (0) * w 6 0]

private theorem actualRow0 (r b g h : ℝ) (z : CValue) (j : Fin 3) :
    complexPot ![r,0,b] g h r 0 z (0,j) = potentialRow0 r g h (rows z) j := by
  fin_cases j <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row0,potentialRow0,rows,reSlots,imSlots,Complex.mul_re,Complex.mul_im]

noncomputable def potentialRow1 (r g h : ℝ) (w : Rows) : Fin 3 → ℂ := ![-((h:ℂ)*r) * w 3 1 - (0) * w 3 2 - (0) * w 4 1 + ((h:ℂ)*r) * w 4 2,
        (0:ℂ) * w 0 2 + ((h:ℂ)*r) * w 3 0 + (0) * w 4 0 + (g:ℂ) * w 5 2 + (r:ℂ) * w 7 2,
        -(0:ℂ) * w 0 1 + (0) * w 3 0 - ((h:ℂ)*r) * w 4 0 - (g:ℂ) * w 5 1 - (r:ℂ) * w 7 1]

private theorem actualRow1 (r b g h : ℝ) (z : CValue) (j : Fin 3) :
    complexPot ![r,0,b] g h r 0 z (1,j) = potentialRow1 r g h (rows z) j := by
  fin_cases j <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row1,potentialRow1,rows,reSlots,imSlots,Complex.mul_re,Complex.mul_im]

noncomputable def potentialRow2 (r g h : ℝ) (w : Rows) : Fin 3 → ℂ := ![(0) * w 3 1 - ((h:ℂ)*r) * w 3 2 - ((h:ℂ)*r) * w 4 1 - (0) * w 4 2,
        -(r:ℂ) * w 0 2 - (0) * w 3 0 + ((h:ℂ)*r) * w 4 0 + (g:ℂ) * w 6 2 + (0:ℂ) * w 7 2,
        (r:ℂ) * w 0 1 + ((h:ℂ)*r) * w 3 0 + (0) * w 4 0 - (g:ℂ) * w 6 1 - (0:ℂ) * w 7 1]

private theorem actualRow2 (r b g h : ℝ) (z : CValue) (j : Fin 3) :
    complexPot ![r,0,b] g h r 0 z (2,j) = potentialRow2 r g h (rows z) j := by
  fin_cases j <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row2,potentialRow2,rows,reSlots,imSlots,Complex.mul_re,Complex.mul_im]

noncomputable def potentialRow3 (r g h : ℝ) (w : Rows) : Fin 3 → ℂ := ![((h:ℂ)*r) * w 1 1 + (0) * w 1 2 - (0) * w 2 1 + ((h:ℂ)*r) * w 2 2,
        -((h:ℂ)*r) * w 1 0 + (0) * w 2 0 - (r:ℂ) * w 5 2 - (0:ℂ) * w 6 2 + (g:ℂ) * w 7 2,
        -(0) * w 1 0 - ((h:ℂ)*r) * w 2 0 + (r:ℂ) * w 5 1 + (0:ℂ) * w 6 1 - (g:ℂ) * w 7 1]

private theorem actualRow3 (r b g h : ℝ) (z : CValue) (j : Fin 3) :
    complexPot ![r,0,b] g h r 0 z (3,j) = potentialRow3 r g h (rows z) j := by
  fin_cases j <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row3,potentialRow3,rows,reSlots,imSlots,Complex.mul_re,Complex.mul_im]

noncomputable def potentialRow4 (r g h : ℝ) (w : Rows) : Fin 3 → ℂ := ![(0) * w 1 1 - ((h:ℂ)*r) * w 1 2 + ((h:ℂ)*r) * w 2 1 + (0) * w 2 2,
        (g:ℂ) * w 0 2 - (0) * w 1 0 - ((h:ℂ)*r) * w 2 0 - (0:ℂ) * w 5 2 + (r:ℂ) * w 6 2,
        -(g:ℂ) * w 0 1 + ((h:ℂ)*r) * w 1 0 - (0) * w 2 0 + (0:ℂ) * w 5 1 - (r:ℂ) * w 6 1]

private theorem actualRow4 (r b g h : ℝ) (z : CValue) (j : Fin 3) :
    complexPot ![r,0,b] g h r 0 z (4,j) = potentialRow4 r g h (rows z) j := by
  fin_cases j <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row4,potentialRow4,rows,reSlots,imSlots,Complex.mul_re,Complex.mul_im]

noncomputable def potentialRow5 (r g h : ℝ) (w : Rows) : Fin 3 → ℂ := ![(0) * w 0 1 - ((h:ℂ)*r) * w 0 2 + ((h:ℂ)*r) * w 7 1 + (0) * w 7 2,
        -(0) * w 0 0 - (g:ℂ) * w 1 2 + (r:ℂ) * w 3 2 + (0:ℂ) * w 4 2 - ((h:ℂ)*r) * w 7 0,
        ((h:ℂ)*r) * w 0 0 + (g:ℂ) * w 1 1 - (r:ℂ) * w 3 1 - (0:ℂ) * w 4 1 - (0) * w 7 0]

private theorem actualRow5 (r b g h : ℝ) (z : CValue) (j : Fin 3) :
    complexPot ![r,0,b] g h r 0 z (5,j) = potentialRow5 r g h (rows z) j := by
  fin_cases j <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row5,potentialRow5,rows,reSlots,imSlots,Complex.mul_re,Complex.mul_im]

noncomputable def potentialRow6 (r g h : ℝ) (w : Rows) : Fin 3 → ℂ := ![((h:ℂ)*r) * w 0 1 + (0) * w 0 2 - (0) * w 7 1 + ((h:ℂ)*r) * w 7 2,
        -((h:ℂ)*r) * w 0 0 - (g:ℂ) * w 2 2 + (0:ℂ) * w 3 2 - (r:ℂ) * w 4 2 + (0) * w 7 0,
        -(0) * w 0 0 + (g:ℂ) * w 2 1 - (0:ℂ) * w 3 1 + (r:ℂ) * w 4 1 - ((h:ℂ)*r) * w 7 0]

private theorem actualRow6 (r b g h : ℝ) (z : CValue) (j : Fin 3) :
    complexPot ![r,0,b] g h r 0 z (6,j) = potentialRow6 r g h (rows z) j := by
  fin_cases j <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row6,potentialRow6,rows,reSlots,imSlots,Complex.mul_re,Complex.mul_im]

noncomputable def potentialRow7 (r g h : ℝ) (w : Rows) : Fin 3 → ℂ := ![-((h:ℂ)*r) * w 5 1 - (0) * w 5 2 + (0) * w 6 1 - ((h:ℂ)*r) * w 6 2,
        -(r:ℂ) * w 1 2 - (0:ℂ) * w 2 2 - (g:ℂ) * w 3 2 + ((h:ℂ)*r) * w 5 0 - (0) * w 6 0,
        (r:ℂ) * w 1 1 + (0:ℂ) * w 2 1 + (g:ℂ) * w 3 1 + (0) * w 5 0 + ((h:ℂ)*r) * w 6 0]

private theorem actualRow7 (r b g h : ℝ) (z : CValue) (j : Fin 3) :
    complexPot ![r,0,b] g h r 0 z (7,j) = potentialRow7 r g h (rows z) j := by
  fin_cases j <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row7,potentialRow7,rows,reSlots,imSlots,Complex.mul_re,Complex.mul_im]

noncomputable def potentialRows (r g h : ℝ) (w : Rows) : Rows :=
  ![potentialRow0 r g h w,potentialRow1 r g h w,potentialRow2 r g h w,potentialRow3 r g h w,potentialRow4 r g h w,potentialRow5 r g h w,potentialRow6 r g h w,potentialRow7 r g h w]

theorem full_charge_one_potential (r b g h : ℝ) (z : CValue) :
    complexPot ![r,0,b] g h r 0 z = pack (potentialRows r g h (rows z)) := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  fin_cases i
  · exact actualRow0 r b g h z j
  · exact actualRow1 r b g h z j
  · exact actualRow2 r b g h z j
  · exact actualRow3 r b g h z j
  · exact actualRow4 r b g h z j
  · exact actualRow5 r b g h z j
  · exact actualRow6 r b g h z j
  · exact actualRow7 r b g h z j

end Input2ConeComparison

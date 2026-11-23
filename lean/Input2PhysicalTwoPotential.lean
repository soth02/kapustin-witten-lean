import Input2PhysicalTwoColumns

set_option autoImplicit false
noncomputable section
open KWStaticKWAlgebra KWSzaHtail258 KWPairPrincipal314 Input2ChargeOnePotentialClifford269
namespace Input2ConeComparison

noncomputable def potRows (A B : ℂ) : Rows :=
  ![0,![0,-Complex.I*A,-A],![0,-A,Complex.I*A],![0,-Complex.I*B,-B],![0,B,-Complex.I*B],0,0,0]

private theorem pot_row0 (r g h : ℝ) (x y : ℂ) (k : Fin 3) :
    complexPot ![r,0,0] g h r 0 (pack (twoRows x y)) (0,k) =
    potRows (r*x+g*y) (g*x-r*y) 0 k := by
  fin_cases k <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row0,reSlots,imSlots,twoRows,pack,potRows,
      Complex.mul_re,Complex.mul_im]

private theorem pot_row1 (r g h : ℝ) (x y : ℂ) (k : Fin 3) :
    complexPot ![r,0,0] g h r 0 (pack (twoRows x y)) (1,k) =
    potRows (r*x+g*y) (g*x-r*y) 1 k := by
  fin_cases k <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row1,reSlots,imSlots,twoRows,pack,potRows,
      Complex.mul_re,Complex.mul_im] <;> ring

private theorem pot_row2 (r g h : ℝ) (x y : ℂ) (k : Fin 3) :
    complexPot ![r,0,0] g h r 0 (pack (twoRows x y)) (2,k) =
    potRows (r*x+g*y) (g*x-r*y) 2 k := by
  fin_cases k <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row2,reSlots,imSlots,twoRows,pack,potRows,
      Complex.mul_re,Complex.mul_im] <;> ring

private theorem pot_row3 (r g h : ℝ) (x y : ℂ) (k : Fin 3) :
    complexPot ![r,0,0] g h r 0 (pack (twoRows x y)) (3,k) =
    potRows (r*x+g*y) (g*x-r*y) 3 k := by
  fin_cases k <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row3,reSlots,imSlots,twoRows,pack,potRows,
      Complex.mul_re,Complex.mul_im] <;> ring

private theorem pot_row4 (r g h : ℝ) (x y : ℂ) (k : Fin 3) :
    complexPot ![r,0,0] g h r 0 (pack (twoRows x y)) (4,k) =
    potRows (r*x+g*y) (g*x-r*y) 4 k := by
  fin_cases k <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row4,reSlots,imSlots,twoRows,pack,potRows,
      Complex.mul_re,Complex.mul_im] <;> ring

private theorem pot_row5 (r g h : ℝ) (x y : ℂ) (k : Fin 3) :
    complexPot ![r,0,0] g h r 0 (pack (twoRows x y)) (5,k) =
    potRows (r*x+g*y) (g*x-r*y) 5 k := by
  fin_cases k <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row5,reSlots,imSlots,twoRows,pack,potRows,
      Complex.mul_re,Complex.mul_im]

private theorem pot_row6 (r g h : ℝ) (x y : ℂ) (k : Fin 3) :
    complexPot ![r,0,0] g h r 0 (pack (twoRows x y)) (6,k) =
    potRows (r*x+g*y) (g*x-r*y) 6 k := by
  fin_cases k <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row6,reSlots,imSlots,twoRows,pack,potRows,
      Complex.mul_re,Complex.mul_im]

private theorem pot_row7 (r g h : ℝ) (x y : ℂ) (k : Fin 3) :
    complexPot ![r,0,0] g h r 0 (pack (twoRows x y)) (7,k) =
    potRows (r*x+g*y) (g*x-r*y) 7 k := by
  fin_cases k <;> apply Complex.ext <;>
    simp [complexPot,complexify,pot_closed_row7,reSlots,imSlots,twoRows,pack,potRows,
      Complex.mul_re,Complex.mul_im]

theorem physical_potential (r b g h : ℝ) (x y : ℂ) :
    complexPot ![r,0,b] g h r 0 (pack (twoRows x y)) =
      pack (potRows (r*x+g*y) (g*x-r*y)) := by
  apply PiLp.ext
  rintro ⟨j,k⟩
  fin_cases j
  · exact pot_row0 r g h x y k
  · exact pot_row1 r g h x y k
  · exact pot_row2 r g h x y k
  · exact pot_row3 r g h x y k
  · exact pot_row4 r g h x y k
  · exact pot_row5 r g h x y k
  · exact pot_row6 r g h x y k
  · exact pot_row7 r g h x y k

noncomputable def spin (v : Fin 3 → ℂ) : Fin 3 → ℂ := ![0,-2*v 2,2*v 1]
noncomputable def genRows (w : Rows) : Rows :=
  ![spin (w 0),spin (w 1)-w 2,spin (w 2)+w 1,spin (w 3),
    spin (w 4),spin (w 5)-w 6,spin (w 6)+w 5,spin (w 7)]
noncomputable def generator (z : CValue) : CValue := pack (genRows (rows z))

theorem gen_two (x y : ℂ) :
    generator (pack (twoRows x y)) = pack (twoRows (2*Complex.I*x) (3*Complex.I*y)) := by
  apply PiLp.ext
  rintro ⟨r,j⟩
  fin_cases r <;> fin_cases j <;> simp [generator,genRows,twoRows,spin,pack,rows] <;> ring_nf <;> simp

end Input2ConeComparison
#print axioms Input2ConeComparison.physical_potential

import Input2CoeffExist569
import Input2AllModeTwoBlock

set_option autoImplicit false
noncomputable section
open KWStaticKWAlgebra KWSzaHtail258 KWPairPrincipal314 Input2ChargeOnePotentialClifford269
namespace Input2ConeComparison

abbrev Rows := Fin 8 → Fin 3 → ℂ
noncomputable def pack (w : Rows) : CValue := fun q => w q.1 q.2
noncomputable def rows (w : CValue) : Rows := fun j k => w (j,k)
@[simp] theorem pack_row (z : Rows) (j : Fin 8) (k : Fin 3) : pack z (j,k) = z j k := rfl
@[simp] theorem row_pack (z : Rows) : rows (pack z) = z := rfl

noncomputable def dir0 (w : Rows) : Rows := ![w 1,-w 0,-w 7,w 6,w 5,-w 4,-w 3,w 2]

theorem principal0 (z : CValue) : principal 0 z = pack (dir0 (rows z)) := by
  change complexify (realRows 0 (reSlots z)) (realRows 0 (imSlots z)) = _
  rw [realRows_zero,realRows_zero]
  apply PiLp.ext
  rintro ⟨r,k⟩
  fin_cases r <;> apply Complex.ext <;> simp [dir0,rows,pack,complexify,reSlots,imSlots,Complex.mul_re,Complex.mul_im]

noncomputable def dir1 (w : Rows) : Rows := ![w 2,w 7,-w 0,-w 5,w 6,w 3,-w 4,-w 1]

theorem principal1 (z : CValue) : principal 1 z = pack (dir1 (rows z)) := by
  change complexify (realRows 1 (reSlots z)) (realRows 1 (imSlots z)) = _
  rw [realRows_one,realRows_one]
  apply PiLp.ext
  rintro ⟨r,k⟩
  fin_cases r <;> apply Complex.ext <;> simp [dir1,rows,pack,complexify,reSlots,imSlots,Complex.mul_re,Complex.mul_im]

noncomputable def dir2 (w : Rows) : Rows := ![w 3,-w 6,w 5,-w 0,w 7,-w 2,w 1,-w 4]

theorem principal2 (z : CValue) : principal 2 z = pack (dir2 (rows z)) := by
  change complexify (realRows 2 (reSlots z)) (realRows 2 (imSlots z)) = _
  rw [realRows_two,realRows_two]
  apply PiLp.ext
  rintro ⟨r,k⟩
  fin_cases r <;> apply Complex.ext <;> simp [dir2,rows,pack,complexify,reSlots,imSlots,Complex.mul_re,Complex.mul_im]

/-- Written 1523's (u₁,v₁) columns after the actual diagonal phase gauge.
Each column has norm two. -/
noncomputable def twoRows (a b : ℂ) : Rows :=
  ![![0,Complex.I*a,a],0,0,0,0,![0,b,-Complex.I*b],![0,-Complex.I*b,-b],![0,a,-Complex.I*a]]

noncomputable def twoEmbed (x : Two) : CValue := pack (twoRows (x 0) (x 1))

theorem physical_derivative (b : ℝ) (x : Two) :
    (-(rho b) : ℝ) • principal 0 (principal 2 (twoEmbed x)) =
      twoEmbed (twoPrincipal b x) := by
  have e0 : twoPrincipal b x 0 = -(rho b : ℂ)*x 1 := by simp [twoPrincipal]
  have e1 : twoPrincipal b x 1 = (rho b : ℂ)*x 0 := by simp [twoPrincipal]
  rw [principal0, principal2]
  apply PiLp.ext
  rintro ⟨r,j⟩
  fin_cases r <;> fin_cases j <;>
    simp [twoEmbed,twoRows,dir0,dir2,rows,pack,Complex.real_smul,e0,e1] <;> ring

end Input2ConeComparison
#print axioms Input2ConeComparison.physical_derivative

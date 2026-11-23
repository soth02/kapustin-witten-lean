import Input2MeridianPotentialRows
set_option autoImplicit false
noncomputable section
open KWSzaHtail258 KWPairPrincipal314 Input2ActualRadialClifford268 Input2ChargeOnePotentialClifford269
namespace Input2ConeComparison

noncomputable def gammaRows (r b : ℝ) (x : Rows) : Rows :=
  (r:ℂ) • dir0 x + (b:ℂ) • dir2 x

noncomputable def rowCoefficient (r b : ℝ) (k : ℂ) (w : Rows) : Rows :=
  -((r⁻¹:ℝ) • gammaRows r b (dir1 (genRows w + (k*Complex.I) • w))) -
    gammaRows r b (potentialRows r (b⁻¹+b) b⁻¹ w) - w

theorem raw_gamma (r b : ℝ) (w : Rows) :
    radialGamma ![r,0,b] (pack w) = pack (gammaRows r b w) := by
  simp only [radialGamma,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Complex.ofReal_zero,zero_smul,add_zero,principal0,principal2,row_pack]
  rfl

theorem raw_coefficient (k : ℤ) (b : ℝ) (w : Rows) :
    Input2CoeffExist569.coeffFormula generator (-k) b (pack w) =
      pack (rowCoefficient (rho b) b (k:ℂ) w) := by
  unfold Input2CoeffExist569.coeffFormula
  change -( ((rho b)⁻¹ : ℝ) • (((rho b : ℂ) • principal 0 (principal 1 _)) +
    ((b:ℂ) • principal 2 (principal 1 _)))) - radialGamma ![rho b,0,b]
      (complexPot ![rho b,0,b] (b⁻¹+b) b⁻¹ (rho b) 0 (pack w)) - pack w = _
  rw [full_charge_one_potential,raw_gamma,principal0,principal2,principal1]
  simp only [generator,row_pack,Int.cast_neg,neg_mul,neg_smul,sub_neg_eq_add]
  rfl

abbrev Four := EuclideanSpace ℂ (Fin 4)
noncomputable def fourRows (t : ℂ) (a b c d : ℂ) : Rows :=
  ![![0,Complex.I*a,-a],![Complex.I*t*b,0,0],![-t*b,0,0],![-Complex.I*t*d,0,0],
    ![-t*d,0,0],![0,c,Complex.I*c],![0,-Complex.I*c,c],![0,a,Complex.I*a]]

noncomputable def fourEmbed (x : Four) : CValue := pack (fourRows (Real.sqrt 2) (x 0) (x 1) (x 2) (x 3))

noncomputable def fourPrincipal (r : ℂ) (x : Four) : Four :=
  (WithLp.equiv 2 (Fin 4 → ℂ)).symm ![-r*x 2,-r*x 3,r*x 0,r*x 1]

noncomputable def fourPotential (k b r t : ℂ) (x : Four) : Four :=
  (WithLp.equiv 2 (Fin 4 → ℂ)).symm
    ![(-k-1)*x 0 + t*r*x 1 + ((k-1)*b/r-r/b)*x 2 + t*r^2/b*x 3,
      t*r*x 0-k*x 1 + t*r^2/b*x 2 + k*b/r*x 3,
      ((k-2)*b/r-r/b)*x 0 + t*r^2/b*x 1 + k*x 2 - t*r*x 3,
      t*r^2/b*x 0 + (k-1)*b/r*x 1 - t*r*x 2 + (k-1)*x 3]

theorem four_derivative (r : ℝ) (x : Four) :
    (-r) • principal 0 (principal 2 (fourEmbed x)) = fourEmbed (fourPrincipal r x) := by
  rw [principal0,principal2]
  apply PiLp.ext
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [fourEmbed,fourRows,fourPrincipal,dir0,dir2,rows,pack,Complex.real_smul] <;> ring
end Input2ConeComparison

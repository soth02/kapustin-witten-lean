import Input2PhysicalTwoPotential

set_option autoImplicit false
noncomputable section
open KWSzaHtail258 KWPairPrincipal314 Input2ActualRadialClifford268 Input2ChargeOnePotentialClifford269
namespace Input2ConeComparison

abbrev pair (a b : ℂ) := pack (twoRows a b)
abbrev complement (a b : ℂ) := pack (potRows a b)

theorem pair_basis (a b : ℂ) :
    pair a b = a • pair 1 0 + b • pair 0 1 := by
  apply PiLp.ext
  rintro ⟨r,j⟩
  fin_cases r <;> fin_cases j <;> simp [pair,twoRows,pack] <;> ring

theorem pair_smul (t a b : ℂ) : t • pair a b = pair (t*a) (t*b) := by
  rw [pair_basis a b,pair_basis (t*a) (t*b),smul_add,smul_smul,smul_smul]
theorem pair_sub (a b c d : ℂ) : pair a b - pair c d = pair (a-c) (b-d) := by
  rw [pair_basis a b,pair_basis c d,pair_basis (a-c) (b-d),sub_smul,sub_smul]
  abel
theorem pair_add (a b c d : ℂ) : pair a b + pair c d = pair (a+c) (b+d) := by
  rw [pair_basis a b,pair_basis c d,pair_basis (a+c) (b+d),add_smul,add_smul]
  abel
theorem pair_neg (a b : ℂ) : -(pair a b) = pair (-a) (-b) := by
  simpa using pair_smul (-1) a b

theorem principal1_two (x y : ℂ) : principal 1 (pair x y) = complement (Complex.I*x) (-Complex.I*y) := by
  rw [principal1]
  apply PiLp.ext
  rintro ⟨r,j⟩
  fin_cases r <;> fin_cases j <;> simp [pair,complement,rows,dir1,twoRows,potRows,pack] <;> ring_nf <;> simp

theorem principal0_complement (x y : ℂ) : principal 0 (complement x y) = pair (-x) (-y) := by
  rw [principal0]
  apply PiLp.ext
  rintro ⟨r,j⟩
  fin_cases r <;> fin_cases j <;> simp [pair,complement,rows,dir0,twoRows,potRows,pack]
theorem principal2_complement (x y : ℂ) : principal 2 (complement x y) = pair (-y) x := by
  rw [principal2]
  apply PiLp.ext
  rintro ⟨r,j⟩
  fin_cases r <;> fin_cases j <;> simp [pair,complement,rows,dir2,twoRows,potRows,pack]

theorem gamma_complement (r b : ℝ) (x y : ℂ) :
    radialGamma ![r,0,b] (complement x y) = pair (r*(-x)+b*(-y)) (r*(-y)+b*x) := by
  simp only [radialGamma,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Complex.ofReal_zero,zero_smul,add_zero,principal0_complement,principal2_complement,pair_smul,pair_add]
  rfl

theorem coefficient_two (k : ℤ) (b : ℝ) (hb : b ∈ Set.Ioo (0:ℝ) 1) (x y : ℂ) :
    Input2CoeffExist569.coeffFormula generator (-k) b (pair x y) =
      pair ((-(k:ℂ)-1)*x + (((k:ℂ)+3)*b/rho b+rho b/b)*y)
        ((((k:ℂ)+2)*b/rho b+rho b/b)*x + (k:ℂ)*y) := by
  have hr : 0 < rho b := Real.sqrt_pos.mpr (by nlinarith [hb.1,hb.2])
  have hρ : (rho b : ℂ)^2 = 1-(b:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1-b^2 from by nlinarith [hb.1,hb.2])
  have hn : (rho b : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hbn : (b:ℂ) ≠ 0 := by exact_mod_cast hb.1.ne'
  unfold Input2CoeffExist569.coeffFormula
  change -( ((rho b)⁻¹ : ℝ) • (((rho b : ℂ) • principal 0 (principal 1 _)) + ((b:ℂ) • principal 2 (principal 1 _)))) - radialGamma ![rho b,0,b] (complexPot ![rho b,0,b] (b⁻¹+b) b⁻¹ (rho b) 0 (pair x y)) - pair x y = _
  rw [← Complex.coe_smul]
  rw [gen_two,pair_smul,pair_sub,principal1_two,principal0_complement,principal2_complement,
    physical_potential,gamma_complement,pair_smul,pair_smul,pair_add,pair_smul,pair_neg,pair_sub,pair_sub]
  push_cast
  apply congrArg₂ pair <;> field_simp [hn,hbn] <;> ring_nf <;>
    simp only [Complex.I_sq,show (rho b : ℂ)^3=(rho b : ℂ)*(1-(b:ℂ)^2) by rw [pow_succ,hρ,mul_comm],hρ] <;> ring

end Input2ConeComparison
#print axioms Input2ConeComparison.coefficient_two

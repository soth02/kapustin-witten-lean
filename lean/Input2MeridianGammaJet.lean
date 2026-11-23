import Input2MovingMeridianGamma
set_option autoImplicit false
noncomputable section
open KWSzaHtail258 KWPairPrincipal314 Input2ActualRadialClifford268 Input2MovingGamma270
open scoped ContDiff
namespace Input2ConeComparison

def movingGamma (w : ℝ → CValue) (b : ℝ) : CValue := radialGamma ![rho b,0,b] (w b)

theorem gamma_rep (r b : ℝ) (z : CValue) :
    radialGamma ![r,0,b] z = r • principalCLM 0 z + b • principalCLM 2 z := by
  simp only [radialGamma,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Complex.ofReal_zero,zero_smul,add_zero,Complex.coe_smul]
  rfl

theorem moving_norm (w : ℝ → CValue) (b : ℝ) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    ‖movingGamma w b‖^2 = ‖w b‖^2 := by
  have h : (rho b)^2 = 1-b^2 := Real.sq_sqrt (by nlinarith [hb.1,hb.2])
  simp [movingGamma,radialGamma_norm_sq,Fin.sum_univ_three,h]

theorem rho_deriv (b : ℝ) (hb : b ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt rho (-b/rho b) b := by
  have hp : 0 < 1-b^2 := by nlinarith [hb.1,hb.2]
  have hs := (((hasDerivAt_id b).pow 2).const_sub 1).sqrt hp.ne'
  convert hs using 1
  simp [rho]
  ring

theorem moving_deriv (w : ℝ → CValue) (b : ℝ) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hw : DifferentiableAt ℝ w b) :
    HasDerivAt (movingGamma w)
      (radialGamma ![-b/rho b,0,1] (w b) + radialGamma ![rho b,0,b] (deriv w b)) b := by
  have h (j : Fin 3) := (principalCLM j).hasFDerivAt.comp_hasDerivAt b hw.hasDerivAt
  have he := ((rho_deriv b hb).smul (h 0)).add ((hasDerivAt_id b).smul (h 2))
  change HasDerivAt (fun t => radialGamma ![rho t,0,t] (w t)) _ b
  simp only [gamma_rep]
  convert he using 1
  simp
  abel

theorem gamma_meridian (m : ℤ) (w : ℝ → CValue) (b : ℝ) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hw : DifferentiableAt ℝ w b) :
    meridian generator m (movingGamma w) b = -movingGamma (meridian generator m w) b := by
  have hr : (rho b:ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (show 0 < 1-b^2 by nlinarith [hb.1,hb.2])).ne'
  have h₂ : (rho b:ℂ)^2 = 1-(b:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1-b^2 by nlinarith [hb.1,hb.2])
  have hd := (moving_deriv w b hb hw).deriv
  have hf (z : CValue) := raw_coefficient (-m) b (rows z)
  simp only [neg_neg] at hf
  have he (z : CValue) : Input2CoeffExist569.coeffFormula generator m b z =
      pack (rowCoefficient (rho b) b ((-m:ℤ):ℂ) (rows z)) := hf z
  have hg (r s : ℝ) (z : CValue) : radialGamma ![r,0,s] z = pack (gammaRows r s (rows z)) := raw_gamma r s (rows z)
  rw [meridian,hd,he]
  change (-rho b) • principal 0 (principal 2 _) + _ = -radialGamma _ ((-rho b) • principal 0 (principal 2 _) + _)
  rw [he,hg,hg,hg]
  simp only [movingGamma,hg,principal0,principal2,row_pack]
  exact congrArg pack (row_gamma (rho b) b hr h₂ ((-m:ℤ):ℂ) (rows (w b)) (rows (deriv w b)))

end Input2ConeComparison
#print axioms Input2ConeComparison.gamma_meridian

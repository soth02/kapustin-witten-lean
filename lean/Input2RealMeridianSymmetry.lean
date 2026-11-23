import Input2MeridianRowAction
set_option autoImplicit false
noncomputable section
open KWSzaHtail258 KWPairPrincipal314
namespace Input2ConeComparison

noncomputable def starRows (w : Rows) : Rows := fun i j => (starRingEnd ℂ) (w i j)
noncomputable def starFibre (w : CValue) : CValue := pack (starRows (rows w))

noncomputable def starCLM : CValue →L[ℝ] CValue :=
  LinearMap.toContinuousLinearMap {
    toFun := starFibre
    map_add' := by intro x y; apply PiLp.ext; rintro ⟨i,j⟩; simp [starFibre,starRows,rows,pack]
    map_smul' := by intro t x; apply PiLp.ext; rintro ⟨i,j⟩; simp [starFibre,starRows,rows,pack,Complex.real_smul] }

theorem star_norm (w : CValue) : ‖starFibre w‖^2 = ‖w‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  simp [starFibre,starRows,rows,pack]

theorem star_deriv {w : ℝ → CValue} {b : ℝ} (hw : DifferentiableAt ℝ w b) :
    deriv (starFibre ∘ w) b = starFibre (deriv w b) := 
  (starCLM.hasFDerivAt.comp_hasDerivAt b hw.hasDerivAt).deriv

private theorem star_potential0 (r g h : ℝ) (w : Rows) (j : Fin 3) :
    (starRingEnd ℂ) (potentialRow0 r g h w j) = potentialRow0 r g h (starRows w) j := by
  fin_cases j <;> simp [potentialRow0,starRows]

private theorem star_potential1 (r g h : ℝ) (w : Rows) (j : Fin 3) :
    (starRingEnd ℂ) (potentialRow1 r g h w j) = potentialRow1 r g h (starRows w) j := by
  fin_cases j <;> simp [potentialRow1,starRows]

private theorem star_potential2 (r g h : ℝ) (w : Rows) (j : Fin 3) :
    (starRingEnd ℂ) (potentialRow2 r g h w j) = potentialRow2 r g h (starRows w) j := by
  fin_cases j <;> simp [potentialRow2,starRows]

private theorem star_potential3 (r g h : ℝ) (w : Rows) (j : Fin 3) :
    (starRingEnd ℂ) (potentialRow3 r g h w j) = potentialRow3 r g h (starRows w) j := by
  fin_cases j <;> simp [potentialRow3,starRows]

private theorem star_potential4 (r g h : ℝ) (w : Rows) (j : Fin 3) :
    (starRingEnd ℂ) (potentialRow4 r g h w j) = potentialRow4 r g h (starRows w) j := by
  fin_cases j <;> simp [potentialRow4,starRows]

private theorem star_potential5 (r g h : ℝ) (w : Rows) (j : Fin 3) :
    (starRingEnd ℂ) (potentialRow5 r g h w j) = potentialRow5 r g h (starRows w) j := by
  fin_cases j <;> simp [potentialRow5,starRows]

private theorem star_potential6 (r g h : ℝ) (w : Rows) (j : Fin 3) :
    (starRingEnd ℂ) (potentialRow6 r g h w j) = potentialRow6 r g h (starRows w) j := by
  fin_cases j <;> simp [potentialRow6,starRows]

private theorem star_potential7 (r g h : ℝ) (w : Rows) (j : Fin 3) :
    (starRingEnd ℂ) (potentialRow7 r g h w j) = potentialRow7 r g h (starRows w) j := by
  fin_cases j <;> simp [potentialRow7,starRows]

theorem star_potential (r g h : ℝ) (w : Rows) :
    starRows (potentialRows r g h w) = potentialRows r g h (starRows w) := by
  funext i j
  fin_cases i
  · exact star_potential0 r g h w j
  · exact star_potential1 r g h w j
  · exact star_potential2 r g h w j
  · exact star_potential3 r g h w j
  · exact star_potential4 r g h w j
  · exact star_potential5 r g h w j
  · exact star_potential6 r g h w j
  · exact star_potential7 r g h w j

theorem star_dir0 (w : Rows) : starRows (dir0 w) = dir0 (starRows w) := by
  funext i j
  fin_cases i <;> simp [starRows,dir0]
theorem star_dir1 (w : Rows) : starRows (dir1 w) = dir1 (starRows w) := by
  funext i j
  fin_cases i <;> simp [starRows,dir1]
theorem star_dir2 (w : Rows) : starRows (dir2 w) = dir2 (starRows w) := by
  funext i j
  fin_cases i <;> simp [starRows,dir2]
theorem star_gen (w : Rows) : starRows (genRows w) = genRows (starRows w) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [starRows,genRows,spin,Matrix.vecHead,Matrix.vecTail,show (starRingEnd ℂ) 2 = 2 from map_natCast _ 2]

theorem star_smul (t : ℂ) (x : Rows) : starRows (t • x) = (starRingEnd ℂ) t • starRows x := by
  ext i j; simp [starRows]
theorem star_rsmul (t : ℝ) (x : Rows) : starRows (t • x) = t • starRows x := by
  ext i j; simp [starRows,Complex.real_smul]
theorem star_neg (x : Rows) : starRows (-x) = -starRows x := by
  ext i j; simp [starRows]
theorem star_add (x y : Rows) : starRows (x+y) = starRows x + starRows y := by
  ext i j; simp [starRows]
theorem star_sub (x y : Rows) : starRows (x-y) = starRows x - starRows y := by
  ext i j; simp [starRows]
theorem star_gamma (r b : ℝ) (x : Rows) : starRows (gammaRows r b x) = gammaRows r b (starRows x) := by
  simp [gammaRows,star_add,star_smul,star_rsmul,star_dir0,star_dir2]

theorem star_coefficient (k : ℤ) (r b : ℝ) (x : Rows) :
    starRows (rowCoefficient r b (k:ℂ) x) = rowCoefficient r b (-k:ℂ) (starRows x) := by
  simp [rowCoefficient,star_neg,star_rsmul,star_smul,star_add,star_sub,star_gamma,star_dir1,
    star_gen,star_potential]

theorem star_meridian (k : ℤ) (w : ℝ → CValue) (b : ℝ) (hw : DifferentiableAt ℝ w b) :
    meridian generator k (starFibre ∘ w) b = starFibre (meridian generator (-k) w b) := by
  rw [meridian,meridian,star_deriv hw]
  have h1 := raw_coefficient (-k) b (starRows (rows (w b)))
  rw [neg_neg] at h1
  have h2 := raw_coefficient k b (rows (w b))
  change (-rho b) • principal 0 (principal 2 (starFibre (deriv w b))) + _ =
    starFibre ((-rho b) • principal 0 (principal 2 (deriv w b)) + _)
  change Input2CoeffExist569.coeffFormula generator k b (starFibre (w b)) = _ at h1
  change Input2CoeffExist569.coeffFormula generator (-k) b (w b) = _ at h2
  simp only [Function.comp_apply]
  rw [h1,h2,principal0,principal2,principal0,principal2]
  exact congrArg pack (show (-rho b) • dir0 (dir2 (starRows (rows (deriv w b)))) +
    rowCoefficient (rho b) b ((-k:ℤ):ℂ) (starRows (rows (w b))) =
    starRows ((-rho b) • dir0 (dir2 (rows (deriv w b))) +
      rowCoefficient (rho b) b k (rows (w b))) from by
    rw [star_add,star_rsmul,star_dir0,star_dir2,star_coefficient,Int.cast_neg])
end Input2ConeComparison
#print axioms Input2ConeComparison.star_meridian

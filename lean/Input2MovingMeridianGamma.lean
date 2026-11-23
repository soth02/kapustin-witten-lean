import Input2MeridianRowAction
set_option autoImplicit false
noncomputable section
open KWSzaHtail258 KWPairPrincipal314 Input2ActualRadialClifford268 Input2ChargeOnePotentialClifford269
namespace Input2ConeComparison

def rowA (r : ℝ) (w : Rows) : Rows := (-r) • dir0 (dir2 w)
def drift (r b : ℝ) (k : ℂ) (w : Rows) : Rows :=
  -((r⁻¹:ℝ) • gammaRows r b (dir1 (genRows w + (k*Complex.I) • w)))

theorem gamma_add (r b : ℝ) (x y : Rows) :
    gammaRows r b (x+y) = gammaRows r b x + gammaRows r b y := by
  ext i j
  fin_cases i <;> simp [gammaRows,dir0,dir2] <;> ring

theorem gamma_sub (r b : ℝ) (x y : Rows) :
    gammaRows r b (x-y) = gammaRows r b x - gammaRows r b y := by
  ext i j
  fin_cases i <;> simp [gammaRows,dir0,dir2] <;> ring

def motion (r b : ℝ) (k : ℂ) (w v : Rows) : Rows :=
  rowA r (gammaRows (-b/r) 1 w + gammaRows r b v) +
    drift r b k (gammaRows r b w) + gammaRows r b (rowA r v + drift r b k w)


theorem gamma_smul (r b : ℝ) (a : ℂ) (x : Rows) :
    gammaRows r b (a • x) = a • gammaRows r b x := by
  ext i j
  fin_cases i <;> simp [gammaRows,dir0,dir2] <;> ring

theorem gamma_neg (r b : ℝ) (x : Rows) : gammaRows r b (-x) = -gammaRows r b x := by
  simpa using gamma_smul r b (-1) x

theorem gamma_square (r b : ℝ) (hs : (r:ℂ)^2 = 1-(b:ℂ)^2) (x : Rows) :
    gammaRows r b (gammaRows r b x) = -x := by
  ext i j
  fin_cases i <;> simp [gammaRows,dir0,dir2] <;> ring_nf <;> rw [hs] <;> ring

private theorem gen_gamma_row0 (r b : ℝ) (w : Rows) (j : Fin 3) :
    genRows (gammaRows r b w) 0 j = (gammaRows r b (genRows w) + (r:ℂ) • dir1 w) 0 j := by
  fin_cases j <;> simp [genRows,gammaRows,dir0,dir1,dir2,spin,Matrix.vecHead,Matrix.vecTail,Complex.real_smul] <;> ring

private theorem gen_gamma_row1 (r b : ℝ) (w : Rows) (j : Fin 3) :
    genRows (gammaRows r b w) 1 j = (gammaRows r b (genRows w) + (r:ℂ) • dir1 w) 1 j := by
  fin_cases j <;> simp [genRows,gammaRows,dir0,dir1,dir2,spin,Matrix.vecHead,Matrix.vecTail,Complex.real_smul] <;> ring

private theorem gen_gamma_row2 (r b : ℝ) (w : Rows) (j : Fin 3) :
    genRows (gammaRows r b w) 2 j = (gammaRows r b (genRows w) + (r:ℂ) • dir1 w) 2 j := by
  fin_cases j <;> simp [genRows,gammaRows,dir0,dir1,dir2,spin,Matrix.vecHead,Matrix.vecTail,Complex.real_smul] <;> ring

private theorem gen_gamma_row3 (r b : ℝ) (w : Rows) (j : Fin 3) :
    genRows (gammaRows r b w) 3 j = (gammaRows r b (genRows w) + (r:ℂ) • dir1 w) 3 j := by
  fin_cases j <;> simp [genRows,gammaRows,dir0,dir1,dir2,spin,Matrix.vecHead,Matrix.vecTail,Complex.real_smul] <;> ring

private theorem gen_gamma_row4 (r b : ℝ) (w : Rows) (j : Fin 3) :
    genRows (gammaRows r b w) 4 j = (gammaRows r b (genRows w) + (r:ℂ) • dir1 w) 4 j := by
  fin_cases j <;> simp [genRows,gammaRows,dir0,dir1,dir2,spin,Matrix.vecHead,Matrix.vecTail,Complex.real_smul] <;> ring

private theorem gen_gamma_row5 (r b : ℝ) (w : Rows) (j : Fin 3) :
    genRows (gammaRows r b w) 5 j = (gammaRows r b (genRows w) + (r:ℂ) • dir1 w) 5 j := by
  fin_cases j <;> simp [genRows,gammaRows,dir0,dir1,dir2,spin,Matrix.vecHead,Matrix.vecTail,Complex.real_smul] <;> ring

private theorem gen_gamma_row6 (r b : ℝ) (w : Rows) (j : Fin 3) :
    genRows (gammaRows r b w) 6 j = (gammaRows r b (genRows w) + (r:ℂ) • dir1 w) 6 j := by
  fin_cases j <;> simp [genRows,gammaRows,dir0,dir1,dir2,spin,Matrix.vecHead,Matrix.vecTail,Complex.real_smul] <;> ring

private theorem gen_gamma_row7 (r b : ℝ) (w : Rows) (j : Fin 3) :
    genRows (gammaRows r b w) 7 j = (gammaRows r b (genRows w) + (r:ℂ) • dir1 w) 7 j := by
  fin_cases j <;> simp [genRows,gammaRows,dir0,dir1,dir2,spin,Matrix.vecHead,Matrix.vecTail,Complex.real_smul] <;> ring
theorem gen_gamma (r b : ℝ) (w : Rows) :
    genRows (gammaRows r b w) = gammaRows r b (genRows w) + (r:ℂ) • dir1 w := by
  ext i j
  fin_cases i
  · exact gen_gamma_row0 r b w j
  · exact gen_gamma_row1 r b w j
  · exact gen_gamma_row2 r b w j
  · exact gen_gamma_row3 r b w j
  · exact gen_gamma_row4 r b w j
  · exact gen_gamma_row5 r b w j
  · exact gen_gamma_row6 r b w j
  · exact gen_gamma_row7 r b w j

private theorem dir1_add (w v : Rows) : dir1 (w+v) = dir1 w + dir1 v := by
  ext i j
  fin_cases i <;> simp [dir1] <;> ring
private theorem dir1_smul (c : ℂ) (w : Rows) : dir1 (c • w) = c • dir1 w := by
  ext i j
  fin_cases i <;> simp [dir1]
private theorem dir1_square (w : Rows) : dir1 (dir1 w) = -w := by
  ext i j
  fin_cases i <;> simp [dir1]
private theorem dir1_gamma (r b : ℝ) (w : Rows) : dir1 (gammaRows r b w) = -gammaRows r b (dir1 w) := by
  ext i j
  fin_cases i <;> simp [gammaRows,dir0,dir1,dir2] <;> ring

private theorem drift_gamma (r b : ℝ) (hr : (r:ℂ) ≠ 0) (hs : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (k : ℂ) (w : Rows) :
    drift r b k (gammaRows r b w) + gammaRows r b (drift r b k w) = gammaRows r b w := by
  have h (x : Rows) : drift r b k x =
      -((r:ℂ)⁻¹ • gammaRows r b (dir1 (genRows x + (k*Complex.I) • x))) := by
    simp only [drift,←Complex.ofReal_inv,Complex.coe_smul]
  have e : genRows (gammaRows r b w) + (k*Complex.I) • gammaRows r b w =
      gammaRows r b (genRows w + (k*Complex.I) • w) + (r:ℂ) • dir1 w := by
    rw [gen_gamma,gamma_add,gamma_smul]; abel
  rw [h,h,e,dir1_add,dir1_smul,dir1_gamma,dir1_square,gamma_add,gamma_neg,gamma_square _ _ hs,
    gamma_smul,gamma_neg,gamma_neg,gamma_smul,gamma_square _ _ hs]
  simp [smul_add,smul_neg,smul_smul,hr]
  rw [← Complex.coe_smul, smul_smul,inv_mul_cancel₀ hr,one_smul]

private theorem rowA_add (r : ℝ) (w v : Rows) : rowA r (w+v) = rowA r w + rowA r v := by
  ext i j
  fin_cases i <;> simp [rowA,dir0,dir2,Complex.real_smul] <;> ring

private theorem rowA_gamma (r b : ℝ) (v : Rows) :
    rowA r (gammaRows r b v) = -gammaRows r b (rowA r v) := by
  ext i j
  fin_cases i <;> simp [rowA,gammaRows,dir0,dir2,Complex.real_smul] <;> ring

private theorem rowA_gamma_prime (r b : ℝ) (hr : (r:ℂ) ≠ 0) (w : Rows) :
    rowA r (gammaRows (-b/r) 1 w) = gammaRows r b w := by
  ext i j
  fin_cases i <;> simp [rowA,gammaRows,dir0,dir2,Complex.real_smul] <;> field_simp [hr] <;> ring

theorem kinetic_gamma (r b : ℝ) (hr : (r:ℂ) ≠ 0) (hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (k : ℂ) (w v : Rows) : motion r b k w v = (2:ℂ) • gammaRows r b w := by
  unfold motion
  rw [rowA_add,rowA_gamma_prime _ _ hr,rowA_gamma,gamma_add,two_smul]
  have h := drift_gamma r b hr hr₂ k w
  calc
    _ = gammaRows r b w + (drift r b k (gammaRows r b w) + gammaRows r b (drift r b k w)) := by abel
    _ = _ := by rw [h]

def modelW (r b : ℝ) (w : Rows) : Rows := -(gammaRows r b (potentialRows r (b⁻¹+b) b⁻¹ w)) - w

theorem potential_gamma (r b : ℝ) (w : Rows) :
    modelW r b (gammaRows r b w) + gammaRows r b (modelW r b w) = (-2:ℂ) • gammaRows r b w := by
  have h := complexW_anticomm ![r,0,b] (b⁻¹+b) b⁻¹ r 0 (pack w)
  rw [raw_gamma,full_charge_one_potential,full_charge_one_potential,raw_gamma,raw_gamma] at h
  change pack (modelW r b (gammaRows r b w)) + radialGamma ![r,0,b] (pack (modelW r b w)) =
    (-2:ℂ) • pack (gammaRows r b w) at h
  rw [raw_gamma] at h
  exact congrArg rows h

theorem row_gamma (r b : ℝ) (hr : (r:ℂ) ≠ 0) (hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (k : ℂ) (w v : Rows) :
    rowA r (gammaRows (-b/r) 1 w + gammaRows r b v) + rowCoefficient r b k (gammaRows r b w) =
      -gammaRows r b (rowA r v + rowCoefficient r b k w) := by
  have e (z : Rows) : rowCoefficient r b k z = drift r b k z + modelW r b z := by
    unfold rowCoefficient drift modelW
    abel
  rw [e,e,←add_assoc (rowA r v), gamma_add]
  have h := kinetic_gamma r b hr hr₂ k w v
  unfold motion at h
  have h' := potential_gamma r b w
  rw [neg_smul] at h'
  exact eq_neg_of_add_eq_zero_left (by rw [←neg_add_cancel ((2:ℂ) • gammaRows r b w), ←h',←h]; abel)

end Input2ConeComparison
#print axioms Input2ConeComparison.row_gamma

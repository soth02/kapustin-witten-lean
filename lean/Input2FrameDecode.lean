import Input2FrameGeometry
set_option autoImplicit false
noncomputable section
open KWSzaHtail258 Input2ActualRadialClifford268
namespace Input2ConeComparison

noncomputable def readTwo (z : CValue) : Two :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm
    ![(z (7,1)-Complex.I*z (0,1)+z (0,2)+Complex.I*z (7,2))/4,
      (z (5,1)+Complex.I*z (6,1)-z (6,2)+Complex.I*z (5,2))/4]

noncomputable def readFour (z : CValue) : Four :=
  (WithLp.equiv 2 (Fin 4 → ℂ)).symm
    ![(z (7,1)-Complex.I*z (0,1)-z (0,2)-Complex.I*z (7,2))/4,
      (Real.sqrt 2 : ℂ)*(-z (2,0)-Complex.I*z (1,0))/4,
      (z (5,1)+Complex.I*z (6,1)+z (6,2)-Complex.I*z (5,2))/4,
      (Real.sqrt 2 : ℂ)*(-z (4,0)+Complex.I*z (3,0))/4]

noncomputable def selectUpper (z : CValue) : CValue := fun p =>
  if (p.1=0 ∨ p.1=5 ∨ p.1=6 ∨ p.1=7) ↔ p.2=0 then 0 else z p

private theorem decode_row0 (z : CValue) (j : Fin 3) :
    halfFrame (readTwo z) (readFour z) (readTwo (starFibre z)) (readFour (starFibre z)) (0,j) =
      selectUpper z (0,j) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  fin_cases j <;>
    simp [halfFrame,sixFrame,twoEmbed,fourEmbed,readTwo,readFour,twoRows,fourRows,pack,rows,
      starFibre,starRows,selectUpper,Matrix.vecHead,Matrix.vecTail,show (starRingEnd ℂ) 4 = 4 from map_natCast _ 4] <;>
    ring_nf
  all_goals simp [Complex.I_sq,h]


private theorem decode_row1 (z : CValue) (j : Fin 3) :
    halfFrame (readTwo z) (readFour z) (readTwo (starFibre z)) (readFour (starFibre z)) (1,j) =
      selectUpper z (1,j) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  fin_cases j <;>
    simp [halfFrame,sixFrame,twoEmbed,fourEmbed,readTwo,readFour,twoRows,fourRows,pack,rows,
      starFibre,starRows,selectUpper,Matrix.vecHead,Matrix.vecTail,show (starRingEnd ℂ) 4 = 4 from map_natCast _ 4]
  all_goals ring_nf
  all_goals simp [Complex.I_sq,h]
  all_goals ring

private theorem decode_row2 (z : CValue) (j : Fin 3) :
    halfFrame (readTwo z) (readFour z) (readTwo (starFibre z)) (readFour (starFibre z)) (2,j) =
      selectUpper z (2,j) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  fin_cases j <;>
    simp [halfFrame,sixFrame,twoEmbed,fourEmbed,readTwo,readFour,twoRows,fourRows,pack,rows,
      starFibre,starRows,selectUpper,Matrix.vecHead,Matrix.vecTail,show (starRingEnd ℂ) 4 = 4 from map_natCast _ 4]
  all_goals ring_nf
  all_goals simp [Complex.I_sq,h]
  all_goals ring

private theorem decode_row3 (z : CValue) (j : Fin 3) :
    halfFrame (readTwo z) (readFour z) (readTwo (starFibre z)) (readFour (starFibre z)) (3,j) =
      selectUpper z (3,j) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  fin_cases j <;>
    simp [halfFrame,sixFrame,twoEmbed,fourEmbed,readTwo,readFour,twoRows,fourRows,pack,rows,
      starFibre,starRows,selectUpper,Matrix.vecHead,Matrix.vecTail,show (starRingEnd ℂ) 4 = 4 from map_natCast _ 4]
  all_goals ring_nf
  all_goals simp [Complex.I_sq,h]
  all_goals ring

private theorem decode_row4 (z : CValue) (j : Fin 3) :
    halfFrame (readTwo z) (readFour z) (readTwo (starFibre z)) (readFour (starFibre z)) (4,j) =
      selectUpper z (4,j) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  fin_cases j <;>
    simp [halfFrame,sixFrame,twoEmbed,fourEmbed,readTwo,readFour,twoRows,fourRows,pack,rows,
      starFibre,starRows,selectUpper,Matrix.vecHead,Matrix.vecTail,show (starRingEnd ℂ) 4 = 4 from map_natCast _ 4]
  all_goals ring_nf
  all_goals simp [Complex.I_sq,h]
  all_goals ring

private theorem decode_row5 (z : CValue) (j : Fin 3) :
    halfFrame (readTwo z) (readFour z) (readTwo (starFibre z)) (readFour (starFibre z)) (5,j) =
      selectUpper z (5,j) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  fin_cases j <;>
    simp [halfFrame,sixFrame,twoEmbed,fourEmbed,readTwo,readFour,twoRows,fourRows,pack,rows,
      starFibre,starRows,selectUpper,Matrix.vecHead,Matrix.vecTail,show (starRingEnd ℂ) 4 = 4 from map_natCast _ 4] <;>
    ring_nf
  all_goals simp [Complex.I_sq,h]


private theorem decode_row6 (z : CValue) (j : Fin 3) :
    halfFrame (readTwo z) (readFour z) (readTwo (starFibre z)) (readFour (starFibre z)) (6,j) =
      selectUpper z (6,j) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  fin_cases j <;>
    simp [halfFrame,sixFrame,twoEmbed,fourEmbed,readTwo,readFour,twoRows,fourRows,pack,rows,
      starFibre,starRows,selectUpper,Matrix.vecHead,Matrix.vecTail,show (starRingEnd ℂ) 4 = 4 from map_natCast _ 4] <;>
    ring_nf
  all_goals simp [Complex.I_sq,h]


private theorem decode_row7 (z : CValue) (j : Fin 3) :
    halfFrame (readTwo z) (readFour z) (readTwo (starFibre z)) (readFour (starFibre z)) (7,j) =
      selectUpper z (7,j) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  fin_cases j <;>
    simp [halfFrame,sixFrame,twoEmbed,fourEmbed,readTwo,readFour,twoRows,fourRows,pack,rows,
      starFibre,starRows,selectUpper,Matrix.vecHead,Matrix.vecTail,show (starRingEnd ℂ) 4 = 4 from map_natCast _ 4] <;>
    ring_nf
  all_goals simp [Complex.I_sq,h]


theorem decode_half (z : CValue) :
    halfFrame (readTwo z) (readFour z) (readTwo (starFibre z)) (readFour (starFibre z)) = selectUpper z := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  fin_cases i
  · exact decode_row0 z j
  · exact decode_row1 z j
  · exact decode_row2 z j
  · exact decode_row3 z j
  · exact decode_row4 z j
  · exact decode_row5 z j
  · exact decode_row6 z j
  · exact decode_row7 z j

private theorem mask_gamma0 (r b : ℝ) (z : CValue) (j : Fin 3) :
    selectUpper (-(pack (gammaRows r b (rows z)))) (0,j) =
      -(pack (gammaRows r b (rows (z-selectUpper z))) (0,j)) := by
  fin_cases j <;> simp [selectUpper,pack,rows,gammaRows,dir0,dir2]

private theorem mask_gamma1 (r b : ℝ) (z : CValue) (j : Fin 3) :
    selectUpper (-(pack (gammaRows r b (rows z)))) (1,j) =
      -(pack (gammaRows r b (rows (z-selectUpper z))) (1,j)) := by
  fin_cases j <;> simp [selectUpper,pack,rows,gammaRows,dir0,dir2]

private theorem mask_gamma2 (r b : ℝ) (z : CValue) (j : Fin 3) :
    selectUpper (-(pack (gammaRows r b (rows z)))) (2,j) =
      -(pack (gammaRows r b (rows (z-selectUpper z))) (2,j)) := by
  fin_cases j <;> simp [selectUpper,pack,rows,gammaRows,dir0,dir2]

private theorem mask_gamma3 (r b : ℝ) (z : CValue) (j : Fin 3) :
    selectUpper (-(pack (gammaRows r b (rows z)))) (3,j) =
      -(pack (gammaRows r b (rows (z-selectUpper z))) (3,j)) := by
  fin_cases j <;> simp [selectUpper,pack,rows,gammaRows,dir0,dir2]

private theorem mask_gamma4 (r b : ℝ) (z : CValue) (j : Fin 3) :
    selectUpper (-(pack (gammaRows r b (rows z)))) (4,j) =
      -(pack (gammaRows r b (rows (z-selectUpper z))) (4,j)) := by
  fin_cases j <;> simp [selectUpper,pack,rows,gammaRows,dir0,dir2]

private theorem mask_gamma5 (r b : ℝ) (z : CValue) (j : Fin 3) :
    selectUpper (-(pack (gammaRows r b (rows z)))) (5,j) =
      -(pack (gammaRows r b (rows (z-selectUpper z))) (5,j)) := by
  fin_cases j <;> simp [selectUpper,pack,rows,gammaRows,dir0,dir2]

private theorem mask_gamma6 (r b : ℝ) (z : CValue) (j : Fin 3) :
    selectUpper (-(pack (gammaRows r b (rows z)))) (6,j) =
      -(pack (gammaRows r b (rows (z-selectUpper z))) (6,j)) := by
  fin_cases j <;> simp [selectUpper,pack,rows,gammaRows,dir0,dir2]

private theorem mask_gamma7 (r b : ℝ) (z : CValue) (j : Fin 3) :
    selectUpper (-(pack (gammaRows r b (rows z)))) (7,j) =
      -(pack (gammaRows r b (rows (z-selectUpper z))) (7,j)) := by
  fin_cases j <;> simp [selectUpper,pack,rows,gammaRows,dir0,dir2]

theorem upper_complement (r b : ℝ) (hs : (r:ℂ)^2 = 1-(b:ℂ)^2) (z : CValue) :
    selectUpper z + radialGamma ![r,0,b] (selectUpper (-(radialGamma ![r,0,b] z))) = z := by
  have h (v : CValue) : radialGamma ![r,0,b] v = pack (gammaRows r b (rows v)) := raw_gamma r b (rows v)
  have hU : selectUpper (-(radialGamma ![r,0,b] z)) =
      -(radialGamma ![r,0,b] (z-selectUpper z)) := by
    rw [h,h]
    apply PiLp.ext
    rintro ⟨i,j⟩
    fin_cases i
    · exact mask_gamma0 r b z j
    · exact mask_gamma1 r b z j
    · exact mask_gamma2 r b z j
    · exact mask_gamma3 r b z j
    · exact mask_gamma4 r b z j
    · exact mask_gamma5 r b z j
    · exact mask_gamma6 r b z j
    · exact mask_gamma7 r b z j
  rw [hU,Input2ChargeOnePotentialClifford269.model_radialGamma_neg,h,h]
  simp only [row_pack,gamma_square _ _ hs]
  change selectUpper z + -(-(z-selectUpper z)) = z
  abel

end Input2ConeComparison
#print axioms Input2ConeComparison.decode_half

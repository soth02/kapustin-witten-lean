import Dense05Finite
set_option autoImplicit false
open KWCPhys363 CPhysUnit557ModeBlockCompression275
open scoped Matrix BigOperators
namespace Dense05
noncomputable def lamTab : Matrix (Fin (24+24)) (Fin (24+24)) ℝ := fun i j =>
  Fin.addCases
    (fun r => Fin.addCases (fun c => (if r = c then 1 else 0) + (1/12:ℝ) * (liftZ g2Z r c + liftZ g4Z r c))
      (fun c => (7/6:ℝ) * liftZ gZ r c + (1/6:ℝ) * liftZ g3Z r c) j)
    (fun r => Fin.addCases (fun c => -((7/6:ℝ) * liftZ gZ r c + (1/6:ℝ) * liftZ g3Z r c))
      (fun c => (if r = c then 1 else 0) + (1/12:ℝ) * (liftZ g2Z r c + liftZ g4Z r c)) j) i
noncomputable def modeSqTab : Matrix (Fin (24+24)) (Fin (24+24)) ℝ := fun i j =>
  Fin.addCases
    (fun r => Fin.addCases (fun c => (if r = c then 1 else 0) - liftZ g2Z r c) (fun c => 2 * liftZ gZ r c) j)
    (fun r => Fin.addCases (fun c => -(2 * liftZ gZ r c)) (fun c => (if r = c then 1 else 0) - liftZ g2Z r c) j) i
theorem Lambda_table : CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM = lamTab := by
  ext i j
  refine Fin.addCases (fun r => ?_) (fun r => ?_) i
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) j
    · rw [lambda_rr, G4_table, G2_table]
      simp only [lamTab, Fin.addCases_left, Fin.addCases_right]
    · rw [lambda_ri, G3_table, G_table]
      simp only [lamTab, Fin.addCases_left, Fin.addCases_right]
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) j
    · rw [lambda_ir, G3_table, G_table]
      simp only [lamTab, Fin.addCases_left, Fin.addCases_right]
    · rw [lambda_ii, G4_table, G2_table]
      simp only [lamTab, Fin.addCases_left, Fin.addCases_right]
theorem modeSq_table : CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM = modeSqTab := by
  ext i j
  refine Fin.addCases (fun r => ?_) (fun r => ?_) i
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) j
    · rw [mode_square_rr, G2_table]
      simp only [modeSqTab, Fin.addCases_left, Fin.addCases_right]
    · rw [mode_square_ri, G_table]
      simp only [modeSqTab, Fin.addCases_left, Fin.addCases_right]
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) j
    · rw [mode_square_ir, G_table]
      simp only [modeSqTab, Fin.addCases_left, Fin.addCases_right]
    · rw [mode_square_ii, G2_table]
      simp only [modeSqTab, Fin.addCases_left, Fin.addCases_right]
end Dense05

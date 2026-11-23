import CPhysUnit557RawResidualExpansion240
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557ModeBlockCompression275

/-! Block helpers (S57ModeBlocks, KW643).  Route: accepted
`CPhysUnitLambda145.ModeM_blocks` (ModeM = changeIndex (J48 + 1)),
`J48_square`, `J48_cube`; one new helper for `J48 ^ 4`; the literal
`Lambda = m + 2 • Pi m` is expanded once as a polynomial in `J48`
(Lambda = I + J + (1/12)(J^4 - 2J^3 - J^2 + 2J)), then transported through
the AlgEquiv `changeIndex` and read off block-wise. -/

theorem J48_sq_blocks :
    CPhysUnitLambda145.J48 ^ 2 = Matrix.fromBlocks (-(G * G)) 0 0 (-(G * G)) := by
  rw [CPhysUnitLambda145.J48_square]
  simp only [pow_succ, pow_zero, one_mul]

theorem J48_cube_blocks :
    CPhysUnitLambda145.J48 ^ 3 = Matrix.fromBlocks 0 (-((G * G) * G)) ((G * G) * G) 0 := by
  rw [CPhysUnitLambda145.J48_cube]
  simp only [pow_succ, pow_zero, one_mul]

theorem J48_fourth_blocks :
    CPhysUnitLambda145.J48 ^ 4 =
      Matrix.fromBlocks ((G * G) * (G * G)) 0 0 ((G * G) * (G * G)) := by
  rw [show CPhysUnitLambda145.J48 ^ 4 =
      CPhysUnitLambda145.J48 ^ 2 * CPhysUnitLambda145.J48 ^ 2 by noncomm_ring,
    J48_sq_blocks, Matrix.fromBlocks_multiply]
  simp only [mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg, neg_neg, neg_zero]

theorem ci_ll (M : CPhysUnitLambda145.MatSum48) (r c : Fin 24) :
    CPhysUnitLambda145.changeIndex M (Fin.castAdd 24 r) (Fin.castAdd 24 c) =
      M (Sum.inl r) (Sum.inl c) := by
  rw [← finSumFinEquiv_apply_left r, ← finSumFinEquiv_apply_left c]
  simp only [CPhysUnitLambda145.changeIndex, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]

theorem ci_lr (M : CPhysUnitLambda145.MatSum48) (r c : Fin 24) :
    CPhysUnitLambda145.changeIndex M (Fin.castAdd 24 r) (Fin.natAdd 24 c) =
      M (Sum.inl r) (Sum.inr c) := by
  rw [← finSumFinEquiv_apply_left r, ← finSumFinEquiv_apply_right c]
  simp only [CPhysUnitLambda145.changeIndex, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]

theorem ci_rl (M : CPhysUnitLambda145.MatSum48) (r c : Fin 24) :
    CPhysUnitLambda145.changeIndex M (Fin.natAdd 24 r) (Fin.castAdd 24 c) =
      M (Sum.inr r) (Sum.inl c) := by
  rw [← finSumFinEquiv_apply_right r, ← finSumFinEquiv_apply_left c]
  simp only [CPhysUnitLambda145.changeIndex, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]

theorem ci_rr (M : CPhysUnitLambda145.MatSum48) (r c : Fin 24) :
    CPhysUnitLambda145.changeIndex M (Fin.natAdd 24 r) (Fin.natAdd 24 c) =
      M (Sum.inr r) (Sum.inr c) := by
  rw [← finSumFinEquiv_apply_right r, ← finSumFinEquiv_apply_right c]
  simp only [CPhysUnitLambda145.changeIndex, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]

theorem modeSq_eq :
    CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM =
      CPhysUnitLambda145.changeIndex ((1 : CPhysUnitLambda145.MatSum48) +
        (2 : ℝ) • CPhysUnitLambda145.J48 + CPhysUnitLambda145.J48 ^ 2) := by
  rw [CPhysUnitLambda145.ModeM_blocks]
  have h : (CPhysUnitLambda145.J48 + 1) * (CPhysUnitLambda145.J48 + 1) =
      (1 : CPhysUnitLambda145.MatSum48) + (2 : ℝ) • CPhysUnitLambda145.J48 +
        CPhysUnitLambda145.J48 ^ 2 := by
    simp only [two_smul]
    noncomm_ring
  rw [← h, map_mul]

theorem poly_key (J : CPhysUnitLambda145.MatSum48) :
    (J + 1) * ((J + 1) - 1) * ((J + 1) - (2 : ℝ) • (1 : CPhysUnitLambda145.MatSum48)) *
        ((J + 1) - (3 : ℝ) • (1 : CPhysUnitLambda145.MatSum48)) =
      J ^ 4 - (2 : ℝ) • J ^ 3 - J ^ 2 + (2 : ℝ) • J := by
  have h3 : (3 : ℝ) • (1 : CPhysUnitLambda145.MatSum48) = 1 + 1 + 1 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  rw [h3]
  simp only [two_smul]
  noncomm_ring

theorem Lambda_eq :
    CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM =
      CPhysUnitLambda145.changeIndex ((1 : CPhysUnitLambda145.MatSum48) +
        CPhysUnitLambda145.J48 +
        (1 / 12 : ℝ) • (CPhysUnitLambda145.J48 ^ 4 - (2 : ℝ) • CPhysUnitLambda145.J48 ^ 3 -
          CPhysUnitLambda145.J48 ^ 2 + (2 : ℝ) • CPhysUnitLambda145.J48)) := by
  unfold CPhysUnitLambda145.Lambda CPhysUnitLambda145.Pi
  rw [CPhysUnitLambda145.ModeM_blocks, ← poly_key CPhysUnitLambda145.J48, smul_smul,
    show (2 : ℝ) * (1 / 24) = (1 / 12 : ℝ) by norm_num]
  simp only [map_add, map_smul, map_mul, map_sub, map_one]
  abel

theorem mode_square_rr (r c : Fin 24) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 r) (Fin.castAdd 24 c) =
      (if r = c then 1 else 0) - (G * G) r c := by
  rw [modeSq_eq, ci_ll, J48_sq_blocks]
  simp [CPhysUnitLambda145.J48, Matrix.one_apply]
  try ring
theorem mode_square_ri (r c : Fin 24) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 r) (Fin.natAdd 24 c) =
      2 * G r c := by
  rw [modeSq_eq, ci_lr, J48_sq_blocks]
  simp [CPhysUnitLambda145.J48, Matrix.one_apply]
  try ring
theorem mode_square_ir (r c : Fin 24) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 r) (Fin.castAdd 24 c) =
      -(2 * G r c) := by
  rw [modeSq_eq, ci_rl, J48_sq_blocks]
  simp [CPhysUnitLambda145.J48, Matrix.one_apply]
  try ring
theorem mode_square_ii (r c : Fin 24) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 r) (Fin.natAdd 24 c) =
      (if r = c then 1 else 0) - (G * G) r c := by
  rw [modeSq_eq, ci_rr, J48_sq_blocks]
  simp [CPhysUnitLambda145.J48, Matrix.one_apply]
  try ring
theorem lambda_rr (r c : Fin 24) :
    (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 r) (Fin.castAdd 24 c) =
      (if r = c then 1 else 0) + (1 / 12 : ℝ) * ((G * G) r c + ((G * G) * (G * G)) r c) := by
  rw [Lambda_eq, ci_ll, J48_fourth_blocks, J48_cube_blocks, J48_sq_blocks]
  simp [CPhysUnitLambda145.J48, Matrix.one_apply]
  try ring
theorem lambda_ri (r c : Fin 24) :
    (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 r) (Fin.natAdd 24 c) =
      (7 / 6 : ℝ) * G r c + (1 / 6 : ℝ) * ((G * G) * G) r c := by
  rw [Lambda_eq, ci_lr, J48_fourth_blocks, J48_cube_blocks, J48_sq_blocks]
  simp [CPhysUnitLambda145.J48, Matrix.one_apply]
  try ring
theorem lambda_ir (r c : Fin 24) :
    (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 r) (Fin.castAdd 24 c) =
      -((7 / 6 : ℝ) * G r c + (1 / 6 : ℝ) * ((G * G) * G) r c) := by
  rw [Lambda_eq, ci_rl, J48_fourth_blocks, J48_cube_blocks, J48_sq_blocks]
  simp [CPhysUnitLambda145.J48, Matrix.one_apply]
  try ring
theorem lambda_ii (r c : Fin 24) :
    (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 r) (Fin.natAdd 24 c) =
      (if r = c then 1 else 0) + (1 / 12 : ℝ) * ((G * G) r c + ((G * G) * (G * G)) r c) := by
  rw [Lambda_eq, ci_rr, J48_fourth_blocks, J48_cube_blocks, J48_sq_blocks]
  simp [CPhysUnitLambda145.J48, Matrix.one_apply]
  try ring
end CPhysUnit557ModeBlockCompression275

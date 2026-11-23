import ModelFieldDeriv722
import BochnerModel721
set_option autoImplicit false
noncomputable section
namespace KWXBoundModel724
open KWKerRealSourceBindCore717 KWKerRealDomain722 KWModelFieldDeriv722

set_option maxHeartbeats 800000 in
theorem scaled_block_0_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (0, i) (0, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_0_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (0, i) (1, j) =
    ![![(0 : ℝ), (-32 / 3 : ℝ) * (q 2 ^ 4), (0 : ℝ)],
    ![(32 / 3 : ℝ) * (q 2 ^ 4), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (-2 • (modelCurvature q 0 1)) i j =
    ![![(0 : ℝ), (-32 / 3 : ℝ) * (q 2 ^ 4), (0 : ℝ)],
    ![(32 / 3 : ℝ) * (q 2 ^ 4), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_0_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (0, i) (2, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_0_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (0, i) (3, j) =
    ![![(0 : ℝ), (32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(-32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (modelCurvature q 2 0)) i j =
    ![![(0 : ℝ), (32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(-32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_0_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (0, i) (4, j) =
    ![![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (-(modelHiggsDeriv q 0 0)) i j =
    ![![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_0_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (0, i) (5, j) =
    ![![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (-(modelHiggsDeriv q 0 1)) i j =
    ![![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_0_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (0, i) (6, j) =
    ![![(0 : ℝ), (-32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (modelCurvature q 2 1)) i j =
    ![![(0 : ℝ), (-32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_0_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (0, i) (7, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_1_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (1, i) (0, j) =
    ![![(0 : ℝ), (32 / 3 : ℝ) * (q 2 ^ 4), (0 : ℝ)],
    ![(-32 / 3 : ℝ) * (q 2 ^ 4), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (modelCurvature q 0 1)) i j =
    ![![(0 : ℝ), (32 / 3 : ℝ) * (q 2 ^ 4), (0 : ℝ)],
    ![(-32 / 3 : ℝ) * (q 2 ^ 4), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_1_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (1, i) (1, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_1_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (1, i) (2, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_1_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (1, i) (3, j) =
    ![![(0 : ℝ), (-32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (modelCurvature q 2 1)) i j =
    ![![(0 : ℝ), (-32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_1_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (1, i) (4, j) =
    ![![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (-(modelHiggsDeriv q 1 0)) i j =
    ![![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_1_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (1, i) (5, j) =
    ![![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (-(modelHiggsDeriv q 1 1)) i j =
    ![![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_1_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (1, i) (6, j) =
    ![![(0 : ℝ), (-32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (-2 • (modelCurvature q 2 0)) i j =
    ![![(0 : ℝ), (-32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_1_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (1, i) (7, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_2_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (2, i) (0, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_2_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (2, i) (1, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_2_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (2, i) (2, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_2_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (2, i) (3, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_2_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (2, i) (4, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_2_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (2, i) (5, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_2_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (2, i) (6, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_2_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (2, i) (7, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_3_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (3, i) (0, j) =
    ![![(0 : ℝ), (-32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (-2 • (modelCurvature q 2 0)) i j =
    ![![(0 : ℝ), (-32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_3_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (3, i) (1, j) =
    ![![(0 : ℝ), (32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(-32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (-2 • (modelCurvature q 2 1)) i j =
    ![![(0 : ℝ), (32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(-32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_3_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (3, i) (2, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_3_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (3, i) (3, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_3_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (3, i) (4, j) =
    ![![(0 : ℝ), (0 : ℝ), (16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(0 : ℝ), (0 : ℝ), (8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4)],
    ![(-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (taubesBracket (modelHiggs q 1) (modelHiggs q 2))) i j =
    ![![(0 : ℝ), (0 : ℝ), (16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(0 : ℝ), (0 : ℝ), (8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4)],
    ![(-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_3_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (3, i) (5, j) =
    ![![(0 : ℝ), (0 : ℝ), (-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4)],
    ![(0 : ℝ), (0 : ℝ), (16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (taubesBracket (modelHiggs q 2) (modelHiggs q 0))) i j =
    ![![(0 : ℝ), (0 : ℝ), (-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4)],
    ![(0 : ℝ), (0 : ℝ), (16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_3_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (3, i) (6, j) =
    ![![(0 : ℝ), (-32 / 3 : ℝ) * (q 2 ^ 4) + (-2 : ℝ) * (q 1 ^ 4) + (-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (0 : ℝ)],
    ![(32 / 3 : ℝ) * (q 2 ^ 4) + (2 : ℝ) * (q 1 ^ 4) + (4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (taubesBracket (modelHiggs q 0) (modelHiggs q 1)) - 2 • (modelCurvature q 0 1)) i j =
    ![![(0 : ℝ), (-32 / 3 : ℝ) * (q 2 ^ 4) + (-2 : ℝ) * (q 1 ^ 4) + (-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (0 : ℝ)],
    ![(32 / 3 : ℝ) * (q 2 ^ 4) + (2 : ℝ) * (q 1 ^ 4) + (4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_3_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (3, i) (7, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_4_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (4, i) (0, j) =
    ![![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (modelHiggsDeriv q 0 0) i j =
    ![![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_4_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (4, i) (1, j) =
    ![![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (modelHiggsDeriv q 0 1) i j =
    ![![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_4_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (4, i) (2, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_4_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (4, i) (3, j) =
    ![![(0 : ℝ), (0 : ℝ), (-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(0 : ℝ), (0 : ℝ), (-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4)],
    ![(16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (taubesBracket (modelHiggs q 2) (modelHiggs q 1))) i j =
    ![![(0 : ℝ), (0 : ℝ), (-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(0 : ℝ), (0 : ℝ), (-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4)],
    ![(16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_4_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (4, i) (4, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_4_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (4, i) (5, j) =
    ![![(0 : ℝ), (2 : ℝ) * (q 1 ^ 4) + (4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (0 : ℝ)],
    ![(-2 : ℝ) * (q 1 ^ 4) + (-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (taubesBracket (modelHiggs q 1) (modelHiggs q 0))) i j =
    ![![(0 : ℝ), (2 : ℝ) * (q 1 ^ 4) + (4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (0 : ℝ)],
    ![(-2 : ℝ) * (q 1 ^ 4) + (-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_4_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (4, i) (6, j) =
    ![![(0 : ℝ), (0 : ℝ), (-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4)],
    ![(0 : ℝ), (0 : ℝ), (16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (taubesBracket (modelHiggs q 2) (modelHiggs q 0))) i j =
    ![![(0 : ℝ), (0 : ℝ), (-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4)],
    ![(0 : ℝ), (0 : ℝ), (16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_4_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (4, i) (7, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_5_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (5, i) (0, j) =
    ![![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (modelHiggsDeriv q 1 0) i j =
    ![![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_5_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (5, i) (1, j) =
    ![![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (modelHiggsDeriv q 1 1) i j =
    ![![(0 : ℝ), (0 : ℝ), (-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)],
    ![(0 : ℝ), (0 : ℝ), (8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)],
    ![(8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_5_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (5, i) (2, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_5_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (5, i) (3, j) =
    ![![(0 : ℝ), (0 : ℝ), (8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4)],
    ![(0 : ℝ), (0 : ℝ), (-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (taubesBracket (modelHiggs q 0) (modelHiggs q 2))) i j =
    ![![(0 : ℝ), (0 : ℝ), (8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4)],
    ![(0 : ℝ), (0 : ℝ), (-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_5_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (5, i) (4, j) =
    ![![(0 : ℝ), (-2 : ℝ) * (q 1 ^ 4) + (-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (0 : ℝ)],
    ![(2 : ℝ) * (q 1 ^ 4) + (4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (taubesBracket (modelHiggs q 0) (modelHiggs q 1))) i j =
    ![![(0 : ℝ), (-2 : ℝ) * (q 1 ^ 4) + (-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (0 : ℝ)],
    ![(2 : ℝ) * (q 1 ^ 4) + (4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_5_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (5, i) (5, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_5_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (5, i) (6, j) =
    ![![(0 : ℝ), (0 : ℝ), (-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(0 : ℝ), (0 : ℝ), (-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4)],
    ![(16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (taubesBracket (modelHiggs q 2) (modelHiggs q 1))) i j =
    ![![(0 : ℝ), (0 : ℝ), (-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(0 : ℝ), (0 : ℝ), (-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4)],
    ![(16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_5_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (5, i) (7, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_6_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (6, i) (0, j) =
    ![![(0 : ℝ), (32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(-32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (-2 • (modelCurvature q 2 1)) i j =
    ![![(0 : ℝ), (32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(-32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_6_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (6, i) (1, j) =
    ![![(0 : ℝ), (32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(-32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (modelCurvature q 2 0)) i j =
    ![![(0 : ℝ), (32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ)],
    ![(-32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_6_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (6, i) (2, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_6_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (6, i) (3, j) =
    ![![(0 : ℝ), (32 / 3 : ℝ) * (q 2 ^ 4) + (2 : ℝ) * (q 1 ^ 4) + (4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (0 : ℝ)],
    ![(-32 / 3 : ℝ) * (q 2 ^ 4) + (-2 : ℝ) * (q 1 ^ 4) + (-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (taubesBracket (modelHiggs q 1) (modelHiggs q 0)) + 2 • (modelCurvature q 0 1)) i j =
    ![![(0 : ℝ), (32 / 3 : ℝ) * (q 2 ^ 4) + (2 : ℝ) * (q 1 ^ 4) + (4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (0 : ℝ)],
    ![(-32 / 3 : ℝ) * (q 2 ^ 4) + (-2 : ℝ) * (q 1 ^ 4) + (-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (-2 : ℝ) * (q 0 ^ 4), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_6_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (6, i) (4, j) =
    ![![(0 : ℝ), (0 : ℝ), (8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4)],
    ![(0 : ℝ), (0 : ℝ), (-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (taubesBracket (modelHiggs q 0) (modelHiggs q 2))) i j =
    ![![(0 : ℝ), (0 : ℝ), (8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4)],
    ![(0 : ℝ), (0 : ℝ), (-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_6_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (6, i) (5, j) =
    ![![(0 : ℝ), (0 : ℝ), (16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(0 : ℝ), (0 : ℝ), (8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4)],
    ![(-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (2 • (taubesBracket (modelHiggs q 1) (modelHiggs q 2))) i j =
    ![![(0 : ℝ), (0 : ℝ), (16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)],
    ![(0 : ℝ), (0 : ℝ), (8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4)],
    ![(-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1), (-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_6_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (6, i) (6, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_6_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (6, i) (7, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_7_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (7, i) (0, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_7_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (7, i) (1, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_7_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (7, i) (2, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_7_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (7, i) (3, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_7_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (7, i) (4, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_7_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (7, i) (5, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_7_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (7, i) (6, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

set_option maxHeartbeats 800000 in
theorem scaled_block_7_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    (q 2)^2 * modelQ q ^ 2 * Xmatrix q (7, i) (7, j) =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j := by
  have hQ := (modelQ_pos q hq).ne'
  have hy := hq.ne'
  change (q 2)^2 * modelQ q ^ 2 * adMatrix (0) i j =
    ![![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)],
    ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]] i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [adMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;>
    simp only [modelCurvature, modelHiggsDeriv,
      modelConnection_partial q hq, modelHiggs_partial q hq] <;>
    norm_num [dModelConnection, dModelHiggs, dratio, dnumerator, ddenom, dq,
      numerator, denom, modelHiggs, modelConnection, taubesBracket,
      sigma, Matrix.cons_val, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff] <;>
    field_simp [hQ, hy] <;> simp only [modelQ] <;> ring

end KWXBoundModel724

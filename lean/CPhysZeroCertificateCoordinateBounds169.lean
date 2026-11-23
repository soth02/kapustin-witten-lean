import CPhysZeroCertificateBasis163
import CPhysRealZeroPoleProjector159
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroCertificateCoordinateBounds169
open KWCPhys363
open CPhysZeroCertificateBasis163

noncomputable def basis : Mat24 := fun i j => colsR j i
noncomputable def invGram : Mat24 := Matrix.diagonal (fun i => (gammaR i)⁻¹)
noncomputable def coordinates (r : R24) : R24 := (invGram * basis.transpose).mulVec r
noncomputable def rangeCoordinates (y : R24) : R24 := fun i => if nuR i = 0 then 0 else y i

theorem basis_identities :
    basis.transpose * basis = Matrix.diagonal gammaR ∧
    basis * invGram * basis.transpose = (1 : Mat24) ∧
    (G * G) * basis = basis * Matrix.diagonal nuR := by
  exact literal_basis_gram

theorem reconstruction (r : R24) : basis.mulVec (coordinates r) = r := by
  rw [coordinates, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    basis_identities.2.1, Matrix.one_mulVec]

theorem weighted_norm (y : R24) :
    (∑ i : Fin 24, gammaR i * (y i)^2) =
      (∑ i : Fin 24, (basis.mulVec y i)^2) := by
  rw [CPhysRealZeroPoleProjector159.sum_sq_mulVec, basis_identities.1]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem gamma_ge_one (i : Fin 24) : 1 ≤ gammaR i := by
  fin_cases i <;> norm_num [gammaR]

theorem projector_scalar (i : Fin 24) :
    (1 / 4 : ℝ) * ((nuR i + 1) * (nuR i + 4)) =
      (if nuR i = 0 then 1 else 0) := by
  fin_cases i <;> norm_num [nuR]

theorem shifted_basis (c : ℝ) :
    (G * G + c • (1 : Mat24)) * basis =
      basis * (Matrix.diagonal nuR + c • (1 : Mat24)) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, basis_identities.2.2]

theorem projector_basis : CPhysRealZeroPoleProjector159.P0lit * basis =
    basis * Matrix.diagonal (fun i => if nuR i = 0 then 1 else 0) := by
  unfold CPhysRealZeroPoleProjector159.P0lit
  rw [Matrix.smul_mul, Matrix.mul_assoc, shifted_basis 4,
    ← Matrix.mul_assoc]
  have hs : (G * G + (1 : Mat24)) * basis =
      basis * (Matrix.diagonal nuR + (1 : Mat24)) := by
    simpa using shifted_basis 1
  rw [hs, Matrix.mul_assoc, ← Matrix.mul_smul]
  congr 1
  have hd (c : ℝ) : Matrix.diagonal nuR + c • (1 : Mat24) =
      Matrix.diagonal (fun i => nuR i + c) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp_all
  rw [hd 4]
  have hd1 : Matrix.diagonal nuR + (1 : Mat24) =
      Matrix.diagonal (fun i => nuR i + 1) := by simpa using hd 1
  rw [hd1, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · simp only [if_pos hij]
    exact projector_scalar i
  · simp only [if_neg hij, mul_zero]

theorem range_reconstruction (r : R24) :
    ((1 : Mat24) - CPhysRealZeroPoleProjector159.P0lit).mulVec r =
      basis.mulVec (rangeCoordinates (coordinates r)) := by
  conv_lhs => rw [← reconstruction r]
  rw [Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, projector_basis,
    Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  rw [← Matrix.mulVec_sub]
  have hm : coordinates r -
      (Matrix.diagonal (fun i => if nuR i = 0 then (1 : ℝ) else 0)).mulVec (coordinates r) =
      rangeCoordinates (coordinates r) := by
    funext i
    simp only [Pi.sub_apply, Matrix.mulVec_diagonal, rangeCoordinates]
    split_ifs <;> simp
  exact congrArg (fun z : R24 => basis.mulVec z) hm

theorem range_weighted_norm (r : R24) :
    (∑ i : Fin 24, if nuR i = 0 then 0 else gammaR i * (coordinates r i)^2) =
      (∑ i : Fin 24, (((1 : Mat24) - CPhysRealZeroPoleProjector159.P0lit).mulVec r i)^2) := by
  rw [range_reconstruction, ← weighted_norm]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [rangeCoordinates]
  split_ifs <;> simp

theorem unweighted_le_weighted (y : R24) :
    (∑ i : Fin 24, (y i)^2) ≤ (∑ i : Fin 24, gammaR i * (y i)^2) := by
  apply Finset.sum_le_sum
  intro i hi
  have hg := gamma_ge_one i
  have hy := sq_nonneg (y i)
  nlinarith

theorem literal_zero_basis_coordinate_bounds (r : R24) :
    let O : Mat24 := fun i j => CPhysZeroCertificateBasis163.colsR j i;
    let γ : R24 := CPhysZeroCertificateBasis163.gammaR;
    let ν : R24 := CPhysZeroCertificateBasis163.nuR;
    let Γinv : Mat24 := Matrix.diagonal (fun i => (γ i)⁻¹);
    let y : R24 := (Γinv * O.transpose).mulVec r;
    let P1 : Mat24 := (1 : Mat24) - CPhysRealZeroPoleProjector159.P0lit;
    (∑ i : Fin 24, γ i * (y i) ^ 2) = (∑ i : Fin 24, (r i) ^ 2) ∧
      (∑ i : Fin 24, if ν i = 0 then 0 else γ i * (y i) ^ 2) =
        (∑ i : Fin 24, (P1.mulVec r i) ^ 2) ∧
      (∑ i : Fin 24, (y i) ^ 2) ≤ (∑ i : Fin 24, (r i) ^ 2) ∧
      (∑ i : Fin 24, if ν i = 0 then 0 else (y i) ^ 2) ≤
        (∑ i : Fin 24, (G.mulVec r i) ^ 2) := by
  intro O γ ν Γinv y P1
  have hw : (∑ i : Fin 24, γ i * (y i)^2) = (∑ i : Fin 24, (r i)^2) := by
    have h := weighted_norm (coordinates r)
    rw [reconstruction] at h
    exact h
  have hr := range_weighted_norm r
  have hu := unweighted_le_weighted (coordinates r)
  have hm' : (∑ i : Fin 24, if ν i = 0 then 0 else (y i)^2) ≤
      (∑ i : Fin 24, if ν i = 0 then 0 else γ i * (y i)^2) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hn : ν i = 0
    · simp only [if_pos hn, le_refl]
    · simp only [if_neg hn]
      have hg : 1 ≤ γ i := gamma_ge_one i
      have hy := sq_nonneg (y i)
      nlinarith
  have hg := (CPhysRealZeroPoleProjector159.literal_zero_pole_projector_gap r).2
  refine ⟨hw, hr, ?_, ?_⟩
  · exact hu.trans_eq hw
  · exact (hm'.trans_eq hr).trans hg
end CPhysZeroCertificateCoordinateBounds169

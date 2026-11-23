import CPhysData


set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysOutputPrincipalCoefficient106
theorem literal_output_principal_coefficient
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    (KWCPhys363.M h).transpose * KWCPhys363.A h =
      -(KWCPhys363.s h) • KWCPhys363.X := by
  classical
  -- Step 1a: the signed 8x8 involution Nx is antisymmetric.
  have hNxT : KWCPhys363.Nxᵀ = -KWCPhys363.Nx := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [KWCPhys363.Nx, KWCPhys363.signedMatrix]
  -- Step 1b: Nx squares to -1 on the 8x8 level.
  have hNxNx : KWCPhys363.Nx * KWCPhys363.Nx = -1 := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [KWCPhys363.Nx, KWCPhys363.signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight,
        Matrix.one_apply]
  -- Step 1c: kr is the Kronecker product reindexed by (slot, fibre) = finProdFinEquiv.symm.
  let e : Fin 24 ≃ Fin 8 × Fin 3 := (finProdFinEquiv (m := 8) (n := 3)).symm
  have hkr : ∀ (B : KWCPhys363.Mat8) (D : KWCPhys363.Mat3),
      KWCPhys363.kr B D =
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) B D).submatrix e e := by
    intro B D
    ext i k
    rfl
  have hnegk : ∀ (B : KWCPhys363.Mat8),
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (-B) (1 : KWCPhys363.Mat3) =
        -(Matrix.kroneckerMap (fun x1 x2 => x1 * x2) B (1 : KWCPhys363.Mat3)) := by
    intro B
    ext a b
    simp [Matrix.kroneckerMap_apply]
  -- Step 1d: flattened, X = kr Nx 1 is antisymmetric and squares to -1.
  have hXT : KWCPhys363.Xᵀ = -KWCPhys363.X := by
    rw [KWCPhys363.X, hkr, Matrix.transpose_submatrix, ← Matrix.kroneckerMap_transpose,
      Matrix.transpose_one, hNxT, hnegk]
    rfl
  have hXX : KWCPhys363.X * KWCPhys363.X = -1 := by
    rw [KWCPhys363.X, hkr, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hNxNx,
      Matrix.one_mul, hnegk, Matrix.one_kronecker_one]
    ext i k
    simp [Matrix.one_apply]
  -- Step 2: strict height gives s*s = p, and h^2 + p = 1.
  have hp : 0 ≤ KWCPhys363.p h := by
    unfold KWCPhys363.p
    nlinarith
  have hss : KWCPhys363.s h * KWCPhys363.s h = KWCPhys363.p h := by
    unfold KWCPhys363.s
    exact Real.mul_self_sqrt hp
  have hsum : h ^ 2 + KWCPhys363.p h = 1 := by
    unfold KWCPhys363.p
    ring
  -- Expand (h I + s X)^T (p I - h s X) = (h I - s X)(p I - h s X), keeping the order.
  have hMT : (KWCPhys363.M h).transpose =
      h • (1 : KWCPhys363.Mat24) - KWCPhys363.s h • KWCPhys363.X := by
    rw [KWCPhys363.M, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, hXT, smul_neg, sub_eq_add_neg]
  have hA : KWCPhys363.A h =
      KWCPhys363.p h • (1 : KWCPhys363.Mat24) - (h * KWCPhys363.s h) • KWCPhys363.X := rfl
  have e1 : (h • (1 : KWCPhys363.Mat24) - KWCPhys363.s h • KWCPhys363.X) *
      (KWCPhys363.p h • (1 : KWCPhys363.Mat24) - (h * KWCPhys363.s h) • KWCPhys363.X) =
      (h * KWCPhys363.p h) • (1 : KWCPhys363.Mat24) - (h * (h * KWCPhys363.s h)) • KWCPhys363.X -
        (KWCPhys363.s h * KWCPhys363.p h) • KWCPhys363.X +
        (KWCPhys363.s h * (h * KWCPhys363.s h)) • (KWCPhys363.X * KWCPhys363.X) := by
    have t1 : (h • (1 : KWCPhys363.Mat24)) * (KWCPhys363.p h • (1 : KWCPhys363.Mat24)) =
        (h * KWCPhys363.p h) • (1 : KWCPhys363.Mat24) := by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
    have t2 : (h • (1 : KWCPhys363.Mat24)) * ((h * KWCPhys363.s h) • KWCPhys363.X) =
        (h * (h * KWCPhys363.s h)) • KWCPhys363.X := by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
    have t3 : (KWCPhys363.s h • KWCPhys363.X) * (KWCPhys363.p h • (1 : KWCPhys363.Mat24)) =
        (KWCPhys363.s h * KWCPhys363.p h) • KWCPhys363.X := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    have t4 : (KWCPhys363.s h • KWCPhys363.X) * ((h * KWCPhys363.s h) • KWCPhys363.X) =
        (KWCPhys363.s h * (h * KWCPhys363.s h)) • (KWCPhys363.X * KWCPhys363.X) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, t1, t2, t3, t4]
    abel
  have hc1 : KWCPhys363.s h * (h * KWCPhys363.s h) = h * KWCPhys363.p h := by
    rw [← hss]
    ring
  have hc2 : h * (h * KWCPhys363.s h) + KWCPhys363.s h * KWCPhys363.p h = KWCPhys363.s h := by
    have : h * (h * KWCPhys363.s h) + KWCPhys363.s h * KWCPhys363.p h =
        KWCPhys363.s h * (h ^ 2 + KWCPhys363.p h) := by ring
    rw [this, hsum, mul_one]
  rw [hMT, hA, e1, hXX, hc1, smul_neg]
  calc (h * KWCPhys363.p h) • (1 : KWCPhys363.Mat24) - (h * (h * KWCPhys363.s h)) • KWCPhys363.X -
        (KWCPhys363.s h * KWCPhys363.p h) • KWCPhys363.X +
        -((h * KWCPhys363.p h) • (1 : KWCPhys363.Mat24))
      = -((h * (h * KWCPhys363.s h) + KWCPhys363.s h * KWCPhys363.p h) • KWCPhys363.X) := by
        rw [add_smul]
        abel
    _ = -(KWCPhys363.s h) • KWCPhys363.X := by
        rw [hc2, neg_smul]
end CPhysOutputPrincipalCoefficient106

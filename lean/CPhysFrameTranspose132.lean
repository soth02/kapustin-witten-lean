import CPhysData
import CPhysFrame007
import CPhysFramePeriodChecks057
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
namespace CPhysFrameTranspose132
theorem U_transpose (φ : ℝ) :
    (KWCPhys363.U φ).transpose = KWCPhys363.U (-φ) := by
  have ht : NormedSpace.exp ℝ (φ • KWCPhys363.G).transpose =
      (NormedSpace.exp ℝ (φ • KWCPhys363.G)).transpose := by
    simp_rw [NormedSpace.exp_eq_tsum, Matrix.transpose_tsum,
      Matrix.transpose_smul, Matrix.transpose_pow, Matrix.transpose_smul]
  simpa only [KWCPhys363.U, Matrix.transpose_smul, KWCPhysFrame007.G_skew,
    smul_neg, neg_smul] using ht.symm

theorem Uinv_eq_transpose (φ : ℝ) :
    KWCPhys363.Uinv φ = (KWCPhys363.U φ).transpose := by
  letI : SeminormedRing KWCPhys363.Mat24 := Matrix.linftyOpSemiNormedRing
  letI : NormedRing KWCPhys363.Mat24 := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ KWCPhys363.Mat24 := Matrix.linftyOpNormedAlgebra
  rw [U_transpose]
  unfold KWCPhys363.Uinv KWCPhys363.U
  rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_exp, neg_smul]

theorem U_orthogonal (φ : ℝ) :
    (KWCPhys363.U φ).transpose * KWCPhys363.U φ = (1 : KWCPhys363.Mat24) ∧
      KWCPhys363.U φ * (KWCPhys363.U φ).transpose = (1 : KWCPhys363.Mat24) := by
  rw [U_transpose]
  constructor
  · rw [← CPhysFramePeriodicity057.U_add, neg_add_cancel,
      CPhysFramePeriodChecks057.U_zero]
  · rw [← CPhysFramePeriodicity057.U_add, add_neg_cancel,
      CPhysFramePeriodChecks057.U_zero]
end CPhysFrameTranspose132

import GeneralPhysicalOperators
import GeneralResidualAlgebra
import GeneralPairDefect
import GeneralPhysicalLog

/-! The actual finite-root scalar residual and its exact sign/equality cases.
This is a pointwise scalar certificate on y>0; it supplies no global comparison
principle and no full Kapustin--Witten existence theorem. -/
noncomputable section
open scoped BigOperators
namespace KWGeneralPhysicalResidual
open KWPhysicalPairCoefficient KWPhysicalStructuralJet KWPhysicalJetGeometry
open KWGeneralPairDefect KWGeneralPhysicalOperators

theorem residual_identity (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    KWGeneralPhysicalOperators.residual centers x w y = -(1/2:ℝ)*defect centers x w y := by
  rw [KWGeneralPhysicalOperators.residual, laplacian_eq centers x w y hy,
    gradientSq_eq centers x w y hy]
  change KWGeneralResidualAlgebra.chainResidual (R centers x w y) (first centers x w y)
    (heightMixed centers x w y) (mixed centers x w y) (G centers x w y)
    (fullAmplitude centers x w y) (heightFirst centers x w y) (heightSecond centers x w y)
    y (planarPotential centers x w) = _
  exact KWGeneralResidualAlgebra.general_residual_identity
    (R centers x w y) (first centers x w y) (heightMixed centers x w y)
    (mixed centers x w y) (G centers x w y) (separation centers)
    (fullAmplitude centers x w y) (heightFirst centers x w y) (heightSecond centers x w y)
    y (centers.length:ℝ) (planarPotential centers x w)
    (fun i => ne_of_gt (R_positive centers x w y hy i)) (mixed_symmetric centers x w y)
    (physical_euler centers x w y) (physical_differentiated_euler centers x w y)
    (physical_wave centers x w y) (endpoint_planar centers x w y)
    (dot_geometry centers x w y hy)

theorem residual_nonpositive (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    KWGeneralPhysicalOperators.residual centers x w y ≤ 0 := by
  rw [residual_identity centers x w y hy]
  have h := defect_nonnegative centers x w y hy
  linarith

theorem residual_negative (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y)
    (i j : Fin centers.length) (h : centers[i.val] ≠ centers[j.val]) :
    KWGeneralPhysicalOperators.residual centers x w y < 0 := by
  rw [residual_identity centers x w y hy]
  have hp := defect_positive centers x w y hy i j h
  linarith

theorem residual_zero_iff (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    KWGeneralPhysicalOperators.residual centers x w y = 0 ↔
      ∀ i j : Fin centers.length, centers[i.val] = centers[j.val] := by
  rw [residual_identity centers x w y hy]
  constructor
  · intro h
    exact (defect_zero_iff centers x w y hy).mp (by linarith)
  · intro h
    rw [(defect_zero_iff centers x w y hy).mpr h]
    ring

theorem logResidual_identity (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    KWGeneralPhysicalLog.logResidual centers x w y =
      (-(1/2:ℝ)*defect centers x w y)/(fullAmplitude centers x w y)^2 := by
  rw [KWGeneralPhysicalLog.logResidual_identity centers x w y hy,
    residual_identity centers x w y hy]

theorem logResidual_nonpositive (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    KWGeneralPhysicalLog.logResidual centers x w y ≤ 0 := by
  rw [KWGeneralPhysicalLog.logResidual_identity centers x w y hy]
  exact div_nonpos_of_nonpos_of_nonneg (residual_nonpositive centers x w y hy) (sq_nonneg _)

theorem logResidual_negative (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y)
    (i j : Fin centers.length) (h : centers[i.val] ≠ centers[j.val]) :
    KWGeneralPhysicalLog.logResidual centers x w y < 0 := by
  rw [KWGeneralPhysicalLog.logResidual_identity centers x w y hy]
  exact div_neg_of_neg_of_pos (residual_negative centers x w y hy i j h)
    (sq_pos_of_pos (fullAmplitude_positive centers x w y hy))

theorem logResidual_zero_iff (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    KWGeneralPhysicalLog.logResidual centers x w y = 0 ↔
      ∀ i j : Fin centers.length, centers[i.val] = centers[j.val] := by
  rw [KWGeneralPhysicalLog.logResidual_identity centers x w y hy]
  have hn := ne_of_gt (sq_pos_of_pos (fullAmplitude_positive centers x w y hy))
  rw [div_eq_zero_iff]
  simp only [hn, or_false, residual_zero_iff centers x w y hy]

end KWGeneralPhysicalResidual

import Bg350
noncomputable section
set_option maxHeartbeats 0
namespace KWL0350
open KWL0321
open KWTargetPerturbation KWStaticKWAlgebra KWOperatorConjugation KWStaticKWReconstruction KWAlignedAugmentedSource KWA1Operator

theorem P149_smul_row0 (c : ℝ) (v : Correction) (p : Point) (hv1 : DifferentiableAt ℝ v.1 p)
    (hv2 : DifferentiableAt ℝ v.2 p) : P149 (c • v) p 0 = c • P149 v p 0 := by
  have h1 := derivatives_smul' c v.1 p hv1
  have h2 := derivatives_smul' c v.2 p hv2
  have e1 : (c • v).1 = c • v.1 := rfl
  have e2 : (c • v).2 = c • v.2 := rfl
  ext k; fin_cases k <;> simp [P149, physicalLinear, e1, e2, h1, h2, linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail, Pi.smul_apply, smul_eq_mul] <;> ring

theorem P149_smul_row1 (c : ℝ) (v : Correction) (p : Point) (hv1 : DifferentiableAt ℝ v.1 p)
    (hv2 : DifferentiableAt ℝ v.2 p) : P149 (c • v) p 1 = c • P149 v p 1 := by
  have h1 := derivatives_smul' c v.1 p hv1
  have h2 := derivatives_smul' c v.2 p hv2
  have e1 : (c • v).1 = c • v.1 := rfl
  have e2 : (c • v).2 = c • v.2 := rfl
  ext k; fin_cases k <;> simp [P149, physicalLinear, e1, e2, h1, h2, linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail, Pi.smul_apply, smul_eq_mul] <;> ring

end KWL0350

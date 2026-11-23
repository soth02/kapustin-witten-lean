import Bg350
noncomputable section
set_option maxHeartbeats 0
namespace KWL0350
open KWL0321
open KWTargetPerturbation KWStaticKWAlgebra KWOperatorConjugation KWStaticKWReconstruction KWAlignedAugmentedSource KWA1Operator

theorem P149_add_row6 (v w : Correction) (p : Point) (hv1 : DifferentiableAt ℝ v.1 p)
    (hv2 : DifferentiableAt ℝ v.2 p) (hw1 : DifferentiableAt ℝ w.1 p) (hw2 : DifferentiableAt ℝ w.2 p) :
    P149 (v + w) p 6 = P149 v p 6 + P149 w p 6 := by
  have h1 := derivatives_add' v.1 w.1 p hv1 hw1
  have h2 := derivatives_add' v.2 w.2 p hv2 hw2
  have e1 : (v + w).1 = v.1 + w.1 := rfl
  have e2 : (v + w).2 = v.2 + w.2 := rfl
  ext k; fin_cases k <;> simp [P149, physicalLinear, e1, e2, h1, h2, linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket] <;> ring

theorem P149_add_row7 (v w : Correction) (p : Point) (hv1 : DifferentiableAt ℝ v.1 p)
    (hv2 : DifferentiableAt ℝ v.2 p) (hw1 : DifferentiableAt ℝ w.1 p) (hw2 : DifferentiableAt ℝ w.2 p) :
    P149 (v + w) p 7 = P149 v p 7 + P149 w p 7 := by
  have h1 := derivatives_add' v.1 w.1 p hv1 hw1
  have h2 := derivatives_add' v.2 w.2 p hv2 hw2
  have e1 : (v + w).1 = v.1 + w.1 := rfl
  have e2 : (v + w).2 = v.2 + w.2 := rfl
  ext k; fin_cases k <;> simp [P149, physicalLinear, e1, e2, h1, h2, linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket] <;> ring

end KWL0350

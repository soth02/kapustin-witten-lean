import L0284
/-! Job 306: derivative additivity (proved) and the named pointwise additivity/homogeneity of the unscaled physical operator at the standard reference
(`Pstd v p := physicalLinear standardReference v p`) for corrections differentiable at `p`. -/
noncomputable section
open Set Filter
open scoped Classical Topology
set_option maxHeartbeats 0

namespace KWL0321
open KWTargetPerturbation KWA3OrdinaryParametrix

/-- The unscaled physical operator at the standard reference background. -/
abbrev Pstd (v : Correction) : KWAlignedAugmentedSource.Output :=
  KWA1Operator.physicalLinear KWA4NahmPhysicalConnection.standardReference v

section Lin
open KWStaticKWAlgebra KWOperatorConjugation KWStaticKWReconstruction KWAlignedAugmentedSource KWA1Operator
open KWA1PullbackJets

theorem derivatives_add' (A B : KWTargetPerturbation.Field) (p : Point)
    (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p) :
    derivatives (A + B) p = derivatives A p + derivatives B p := by
  funext axis
  rw [← fderiv_coordinate (A + B) p (hA.add hB)]
  change (fderiv ℝ (fun q => A q + B q) p) (coordinateVector axis) = _
  rw [fderiv_add hA hB]
  simp only [ContinuousLinearMap.add_apply, fderiv_coordinate A p hA, fderiv_coordinate B p hB, Pi.add_apply]

theorem derivatives_smul' (c : ℝ) (A : KWTargetPerturbation.Field) (p : Point)
    (hA : DifferentiableAt ℝ A p) : derivatives (c • A) p = c • derivatives A p := by
  funext axis
  rw [← fderiv_coordinate (c • A) p (hA.const_smul c)]
  change (fderiv ℝ (fun q => c • A q) p) (coordinateVector axis) = _
  rw [fderiv_const_smul hA]
  simp only [ContinuousLinearMap.smul_apply, fderiv_coordinate A p hA, Pi.smul_apply]

/-- **Named Prop (proof budget)**: pointwise additivity and homogeneity of the unscaled physical operator at
corrections differentiable at `p`. The direct 8-row x 3-component `simp; ring` proof (pattern of
A1BackgroundInteraction.lean:55) exceeded the 300 s named wall guard (build/Lin306.timedout.lean.txt). -/
def PstdLin306 : Prop :=
  (∀ (v w : Correction) (p : Point), DifferentiableAt ℝ v.1 p → DifferentiableAt ℝ v.2 p →
    DifferentiableAt ℝ w.1 p → DifferentiableAt ℝ w.2 p → Pstd (v + w) p = Pstd v p + Pstd w p) ∧
  (∀ (c : ℝ) (v : Correction) (p : Point), DifferentiableAt ℝ v.1 p → DifferentiableAt ℝ v.2 p →
    Pstd (c • v) p = c • Pstd v p)

theorem Pstd_add (hL : PstdLin306) (v w : Correction) (p : Point) (hv1 : DifferentiableAt ℝ v.1 p)
    (hv2 : DifferentiableAt ℝ v.2 p) (hw1 : DifferentiableAt ℝ w.1 p) (hw2 : DifferentiableAt ℝ w.2 p) :
    Pstd (v + w) p = Pstd v p + Pstd w p := hL.1 v w p hv1 hv2 hw1 hw2

theorem Pstd_smul (hL : PstdLin306) (c : ℝ) (v : Correction) (p : Point) (hv1 : DifferentiableAt ℝ v.1 p)
    (hv2 : DifferentiableAt ℝ v.2 p) : Pstd (c • v) p = c • Pstd v p := hL.2 c v p hv1 hv2

end Lin

end KWL0321

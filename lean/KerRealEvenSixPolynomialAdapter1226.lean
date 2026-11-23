import KerRealJoinObjects796

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealEvenSixPolynomialAdapter1226
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

def PolynomialAdapter1224 : Prop :=
  ∀ (d : Data) (z : SpatialPoint),
    KWTargetApproximation.Pr d (insertTime 0 z) = polyP d z ∧
    KWTargetApproximation.Pi d (insertTime 0 z) = polyQ z

theorem polynomial_adapter1226 : PolynomialAdapter1224 := by
  intro d z
  have hx : insertTime 0 z 1 = z 0 := rfl
  have hw : insertTime 0 z 2 = z 1 := rfl
  constructor
  · simp [KWTargetApproximation.Pr, KWTargetApproximation.roots,
      KWScalarCoordinateBridge.polyRe, KWComplexRootPotential.polynomial,
      KWComplexRootPotential.factor, hx, hw, polyP, Complex.mul_re,
      Complex.mul_im]
    <;> ring
  · simp [KWTargetApproximation.Pi, KWTargetApproximation.roots,
      KWScalarCoordinateBridge.polyIm, KWComplexRootPotential.polynomial,
      KWComplexRootPotential.factor, hx, hw, polyQ, Complex.mul_re,
      Complex.mul_im]
    <;> ring

end KerRealEvenSixPolynomialAdapter1226

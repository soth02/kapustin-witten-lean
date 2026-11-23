import KerRealPositiveStrand1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealNegativeStrand1637
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open MeasureTheory
open scoped ContDiff

noncomputable def dMinus (d : Data) : Data := {d with a := -d.a}

theorem polyP_dMinus (d : Data) (z : SpatialPoint) :
    polyP (dMinus d) z = polyP d z := by
  simp only [polyP, dMinus, neg_sq]

theorem lower_transport (a M : ℝ) (weight : SpatialPoint → ℝ)
    (hw : WeightBound a M weight) (z : SpatialPoint) (hz : z ∈ spatialH) :
    Real.exp (-M)*z 2*strandRadius (-a) z*strandRadius (-(-a)) z ≤ weight z := by
  simpa only [neg_neg, mul_comm, mul_left_comm, mul_assoc] using (hw.2.2 z hz).1

theorem upper_transport (a M : ℝ) (weight : SpatialPoint → ℝ)
    (hw : WeightBound a M weight) (z : SpatialPoint) (hz : z ∈ spatialH) :
    weight z ≤ Real.exp M*z 2*strandRadius (-a) z*strandRadius (-(-a)) z := by
  simpa only [neg_neg, mul_comm, mul_left_comm, mul_assoc] using (hw.2.2 z hz).2

theorem weightBound_neg (a M : ℝ) (weight : SpatialPoint → ℝ)
    (hw : WeightBound a M weight) : WeightBound (-a) M weight := by
  exact ⟨hw.1, hw.2.1, fun z hz =>
    ⟨lower_transport a M weight hw z hz, upper_transport a M weight hw z hz⟩⟩

theorem negative_strand_bound1637 (η : ℝ → ℝ) (L : ℝ)
    (hη : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    (h1 : ∀ t : ℝ, t ≤ 1 / 2 → η t = 1)
    (h0 : ∀ t : ℝ, 1 ≤ t → η t = 0)
    (hrange : ∀ t : ℝ, 0 ≤ η t ∧ η t ≤ 1)
    (hd0 : ∀ t : ℝ, (t ≤ 1 / 2 ∨ 1 ≤ t) → deriv η t = 0)
    (hL : ∀ t : ℝ, |deriv η t| ≤ L)
    (b c : SpatialPoint → PairValue) (hb : PairSmooth b) (hc : PairSmooth c)
    (d : Data) (M : ℝ) (weight : SpatialPoint → ℝ)
    (hw : WeightBound d.a M weight) (y : ℝ) (hy : 0 < y)
    (hhor : ∀ z ∈ spatialH,
      pairDerivative b 0 z 0 + pairDerivative b 1 z 1 =
        Real.sqrt 2 * (weight z)⁻¹ * (polyP d z * c z 1 - polyQ z * c z 0) ∧
      pairDerivative b 0 z 1 - pairDerivative b 1 z 0 =
        -Real.sqrt 2 * (weight z)⁻¹ * (polyP d z * c z 0 + polyQ z * c z 1))
    (hbi : Integrable (fun q : Fin 2 → ℝ => ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2))
    (hci : Integrable (fun q : Fin 2 → ℝ => ‖heightDivide 1 c ![q 0, q 1, y]‖ ^ 2)) :
    ‖b ![-d.a, 0, y]‖ ^ 2 ≤
      (Real.exp (2 * M) / Real.pi) *
        (∫ q : Fin 2 → ℝ, ‖heightDivide 1 c ![q 0, q 1, y]‖ ^ 2) +
      (2 * L ^ 2 / Real.pi) *
        (∫ q : Fin 2 → ℝ, ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2)  := by
  have hhorMinus : ∀ z ∈ spatialH,
      pairDerivative b 0 z 0 + pairDerivative b 1 z 1 =
        Real.sqrt 2 * (weight z)⁻¹ * (polyP (dMinus d) z * c z 1 - polyQ z * c z 0) ∧
      pairDerivative b 0 z 1 - pairDerivative b 1 z 0 =
        -Real.sqrt 2 * (weight z)⁻¹ * (polyP (dMinus d) z * c z 0 + polyQ z * c z 1) := by
    intro z hz
    simpa only [polyP_dMinus] using hhor z hz
  exact KerRealPositiveStrand1636.positive_strand_bound1636
    η L hη h1 h0 hrange hd0 hL b c hb hc (dMinus d) M weight
    (weightBound_neg d.a M weight hw) y hy hhorMinus hbi hci
end KerRealNegativeStrand1637

import KerRealNegativeStrand1637
import Variant217
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealTwoStrandHeight1639
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open MeasureTheory
open scoped ContDiff
theorem pompeiuZero_of_cutoff1639 (η : ℝ → ℝ) (L : ℝ)
    (hη : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    (h1 : ∀ t : ℝ, t ≤ 1 / 2 → η t = 1)
    (h0 : ∀ t : ℝ, 1 ≤ t → η t = 0)
    (hrange : ∀ t : ℝ, 0 ≤ η t ∧ η t ≤ 1)
    (hd0 : ∀ t : ℝ, (t ≤ 1 / 2 ∨ 1 ≤ t) → deriv η t = 0)
    (hL : ∀ t : ℝ, |deriv η t| ≤ L) :
    KWSequential713.PompeiuZero := by
  apply KerRealPompeiuZeroVariant217.pompeiuZero_of_variant217 (2 * L ^ 2 / Real.pi)
  intro d ha M weight hw b c K hb hc hK hbL2 hcL2 hKL2 hv hhor s hs
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    KerRealStep5RowA7PompeiuZeroDisk789.height_energy_slices_integrable b hbL2,
    KerRealStep5RowA7PompeiuZeroDisk789.height_energy_slices_integrable c hcL2]
    with y hy hbi hci
  have hconst := KerRealStep5RowA7PompeiuZero779.strands_constant
    d weight b K hb hv y 1 hy zero_lt_one
  rcases hs with rfl | rfl
  · simp only [one_mul]
    rw [← hconst.1]
    exact KerRealPositiveStrand1636.positive_strand_bound1636
      η L hη h1 h0 hrange hd0 hL b c hb hc d M weight hw y hy hhor hbi hci
  · simp only [neg_one_mul]
    rw [← hconst.2]
    exact KerRealNegativeStrand1637.negative_strand_bound1637
      η L hη h1 h0 hrange hd0 hL b c hb hc d M weight hw y hy hhor hbi hci
end KerRealTwoStrandHeight1639

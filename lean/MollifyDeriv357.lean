import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
The literal input2/004/L2 target. All integrals use Lebesgue volume on ℝ;
the real scalar acts on the left. No normalization or evenness of κ is assumed.
Mathlib's convolution uses κ(t) • G(s-t). The swap identity below converts
it to κ(s-t) • G(t), preserving the positive derivative sign.
-/

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Convolution

namespace WZMollifyDeriv357

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem hasDerivAt_mollify {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hκc : HasCompactSupport κ) {G : ℝ → E}
    (hG : MeasureTheory.LocallyIntegrable G) (s : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ t, κ (r - t) • G t)
      (∫ t, deriv κ (s - t) • G t) s := by
  have hκ1 : ContDiff ℝ 1 κ := hκ.of_le (by simp)
  have hswap : (fun r : ℝ => ∫ t, κ (r - t) • G t) =
      MeasureTheory.convolution κ G (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext r
    exact (MeasureTheory.convolution_lsmul_swap (f := κ) (g := G) (x := r)).symm
  rw [hswap, ← MeasureTheory.convolution_lsmul_swap]
  exact hκc.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hκ1 hG s

end WZMollifyDeriv357

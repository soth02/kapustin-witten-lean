import CompactData061
import Rows057

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWCompact061

open KWDensity055 KWDensity056 KWDensity057 KWProjector054 KWPicone053

theorem continuousOn_sCurve061 {a b : ℝ} : ContinuousOn sCurve061 (Set.Icc a b) :=
  (continuousOn_const.sub ((continuousOn_id' _).pow 2)).sqrt

theorem dh {a b : ℝ} (ha : 0 < a) (hb : b < 1) : ∀ x ∈ Set.Icc a b, x ≠ 0 :=
  fun x hx => (mem_Icc_pos ha hb hx).1.ne'
theorem dh2 {a b : ℝ} (ha : 0 < a) (hb : b < 1) : ∀ x ∈ Set.Icc a b, x ^ 2 ≠ 0 :=
  fun x hx => pow_ne_zero 2 (dh ha hb x hx)
theorem ds {a b : ℝ} (ha : 0 < a) (hb : b < 1) : ∀ x ∈ Set.Icc a b, sCurve061 x ≠ 0 :=
  fun x hx => sCurve061_ne_zero (mem_Icc_pos ha hb hx).1 (mem_Icc_pos ha hb hx).2
theorem ds2 {a b : ℝ} (ha : 0 < a) (hb : b < 1) : ∀ x ∈ Set.Icc a b, sCurve061 x ^ 2 ≠ 0 :=
  fun x hx => pow_ne_zero 2 (ds ha hb x hx)
theorem dh2s2 {a b : ℝ} (ha : 0 < a) (hb : b < 1) : ∀ x ∈ Set.Icc a b, x ^ 2 * sCurve061 x ^ 2 ≠ 0 :=
  fun x hx => mul_ne_zero (dh2 ha hb x hx) (ds2 ha hb x hx)

end KWCompact061

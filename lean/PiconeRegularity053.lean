/-
Packet 053, lane B -- regularity suppliers for the derivative-weight (Picone) identity.

This module supplies the analytic side conditions that the parent capstone needs in
order to integrate the frozen pointwise identity of `PiconeCoefficients053` over a
COMPACT subinterval `[a,b]` of the open domain `0 < h < 1`:

  * positivity / nonvanishing of the two denominators `h` and `1 - h^2` on `Set.Icc a b`;
  * `ContinuousOn` for every frozen coefficient and for the three displayed densities;
  * `IntervalIntegrable` for the three densities and for the two residual summands;
  * a kernel-checked record of the pinned fundamental-theorem-of-calculus signature.

Nothing here assumes the pointwise identity itself (lane A); every statement about
`z` and `zd` takes their continuity as a hypothesis, so this module is independent.
-/
import PiconeCoefficients053
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false

namespace KWPicone053

/-! ### 1. Domain facts on the compact interval `Set.Icc a b ⊆ (0,1)`. -/

/-- Every point of `Set.Icc a b` lies in the open domain `(0,1)` when `0 < a` and `b < 1`. -/
theorem mem_domain053 {a b h : ℝ} (ha : 0 < a) (hb : b < 1) (hh : h ∈ Set.Icc a b) :
    0 < h ∧ h < 1 :=
  ⟨lt_of_lt_of_le ha hh.1, lt_of_le_of_lt hh.2 hb⟩

/-- The first denominator is nonzero on `Set.Icc a b`. -/
theorem ne_zero_on_Icc053 {a b h : ℝ} (ha : 0 < a) (hb : b < 1) (hh : h ∈ Set.Icc a b) :
    h ≠ 0 :=
  h_ne_zero053 (mem_domain053 ha hb hh).1

/-- The second denominator is nonzero on `Set.Icc a b`. -/
theorem one_sub_sq_ne_zero_on_Icc053 {a b h : ℝ} (ha : 0 < a) (hb : b < 1)
    (hh : h ∈ Set.Icc a b) : (1 : ℝ) - h ^ 2 ≠ 0 :=
  p053_ne_zero (mem_domain053 ha hb hh).1 (mem_domain053 ha hb hh).2

/-- The weight is strictly positive on `Set.Icc a b` (used by the parent for sign arguments). -/
theorem p053_pos_on_Icc053 {a b h : ℝ} (ha : 0 < a) (hb : b < 1) (hh : h ∈ Set.Icc a b) :
    0 < p053 h :=
  p053_pos (mem_domain053 ha hb hh).1 (mem_domain053 ha hb hh).2

/-- The squared denominator `h^2` is nonzero on `Set.Icc a b`. -/
theorem sq_ne_zero_on_Icc053 {a b h : ℝ} (ha : 0 < a) (hb : b < 1) (hh : h ∈ Set.Icc a b) :
    h ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_zero_on_Icc053 ha hb hh)

/-! ### 2. Continuity of every frozen coefficient on `Set.Icc a b`. -/

/-- `h ↦ 1 - h^2` is continuous on any set; the shared shape behind `p053` and both
    `1 - h^2` denominators. -/
theorem continuousOn_oneSubSq053 {a b : ℝ} :
    ContinuousOn (fun h : ℝ => 1 - h ^ 2) (Set.Icc a b) :=
  (continuous_const.sub (continuous_pow 2)).continuousOn

theorem continuousOn_p053 {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn p053 (Set.Icc a b) := by
  show ContinuousOn (fun h : ℝ => 1 - h ^ 2) (Set.Icc a b)
  exact continuousOn_oneSubSq053

theorem continuousOn_alpha053 (k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (alpha053 k) (Set.Icc a b) := by
  show ContinuousOn (fun h : ℝ => 1 / h - k * h / (1 - h ^ 2)) (Set.Icc a b)
  refine ContinuousOn.sub ?_ ?_
  · exact ContinuousOn.div₀ continuousOn_const (continuousOn_id' _)
      (fun h hh => ne_zero_on_Icc053 ha hb hh)
  · exact ContinuousOn.div₀ (continuousOn_const.mul (continuousOn_id' _))
      continuousOn_oneSubSq053 (fun h hh => one_sub_sq_ne_zero_on_Icc053 ha hb hh)

theorem continuousOn_beta053 (k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (beta053 k) (Set.Icc a b) := by
  show ContinuousOn (fun h : ℝ => (1 - h ^ 2) / h - k * h) (Set.Icc a b)
  refine ContinuousOn.sub ?_ (continuousOn_const.mul (continuousOn_id' _))
  exact ContinuousOn.div₀ continuousOn_oneSubSq053 (continuousOn_id' _)
    (fun h hh => ne_zero_on_Icc053 ha hb hh)

theorem continuousOn_lambda053 (k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (lambda053 k) (Set.Icc a b) := by
  show ContinuousOn (fun h : ℝ => (k + 1) * (k + 2) - k ^ 2 / (1 - h ^ 2)) (Set.Icc a b)
  refine ContinuousOn.sub continuousOn_const ?_
  exact ContinuousOn.div₀ continuousOn_const continuousOn_oneSubSq053
    (fun h hh => one_sub_sq_ne_zero_on_Icc053 ha hb hh)

theorem continuousOn_betaDeriv053 (k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (betaDeriv053 k) (Set.Icc a b) := by
  show ContinuousOn (fun h : ℝ => -(1 / h ^ 2) - 1 - k) (Set.Icc a b)
  refine ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_const) continuousOn_const
  refine ContinuousOn.neg ?_
  exact ContinuousOn.div₀ continuousOn_const (continuousOn_pow 2)
    (fun h hh => sq_ne_zero_on_Icc053 ha hb hh)

/-! ### 3. Continuity of the three displayed densities. -/

theorem continuousOn_energy053 {a b : ℝ} {z zd : ℝ → ℝ} (ha : 0 < a) (hb : b < 1)
    (hz : ContinuousOn z (Set.Icc a b)) (hzd : ContinuousOn zd (Set.Icc a b)) :
    ContinuousOn (energy053 z zd) (Set.Icc a b) := by
  show ContinuousOn (fun h : ℝ => p053 h * (zd h) ^ 2) (Set.Icc a b)
  exact (continuousOn_p053 ha hb).mul (hzd.pow 2)

/-- The `p * (z' - alpha*z)^2` summand of the residual. -/
theorem continuousOn_shiftSq053 (k : ℝ) {a b : ℝ} {z zd : ℝ → ℝ} (ha : 0 < a) (hb : b < 1)
    (hz : ContinuousOn z (Set.Icc a b)) (hzd : ContinuousOn zd (Set.Icc a b)) :
    ContinuousOn (fun h : ℝ => p053 h * (zd h - alpha053 k h * z h) ^ 2) (Set.Icc a b) :=
  (continuousOn_p053 ha hb).mul
    ((hzd.sub ((continuousOn_alpha053 k ha hb).mul hz)).pow 2)

/-- The `lambda * z^2` summand of the residual. -/
theorem continuousOn_potential053 (k : ℝ) {a b : ℝ} {z : ℝ → ℝ} (ha : 0 < a) (hb : b < 1)
    (hz : ContinuousOn z (Set.Icc a b)) :
    ContinuousOn (fun h : ℝ => lambda053 k h * (z h) ^ 2) (Set.Icc a b) :=
  (continuousOn_lambda053 k ha hb).mul (hz.pow 2)

theorem continuousOn_residual053 (k : ℝ) {a b : ℝ} {z zd : ℝ → ℝ} (ha : 0 < a) (hb : b < 1)
    (hz : ContinuousOn z (Set.Icc a b)) (hzd : ContinuousOn zd (Set.Icc a b)) :
    ContinuousOn (residual053 k z zd) (Set.Icc a b) := by
  show ContinuousOn
    (fun h : ℝ => p053 h * (zd h - alpha053 k h * z h) ^ 2 + lambda053 k h * (z h) ^ 2)
    (Set.Icc a b)
  exact (continuousOn_shiftSq053 k ha hb hz hzd).add (continuousOn_potential053 k ha hb hz)

theorem continuousOn_boundary053 (k : ℝ) {a b : ℝ} {z : ℝ → ℝ} (ha : 0 < a) (hb : b < 1)
    (hz : ContinuousOn z (Set.Icc a b)) :
    ContinuousOn (boundary053 k z) (Set.Icc a b) := by
  show ContinuousOn (fun h : ℝ => beta053 k h * (z h) ^ 2) (Set.Icc a b)
  exact (continuousOn_beta053 k ha hb).mul (hz.pow 2)

theorem continuousOn_boundaryDeriv053 (k : ℝ) {a b : ℝ} {z zd : ℝ → ℝ} (ha : 0 < a) (hb : b < 1)
    (hz : ContinuousOn z (Set.Icc a b)) (hzd : ContinuousOn zd (Set.Icc a b)) :
    ContinuousOn (boundaryDeriv053 k z zd) (Set.Icc a b) := by
  show ContinuousOn
    (fun h : ℝ => betaDeriv053 k h * (z h) ^ 2 + beta053 k h * (2 * z h * zd h))
    (Set.Icc a b)
  refine ContinuousOn.add ((continuousOn_betaDeriv053 k ha hb).mul (hz.pow 2)) ?_
  exact (continuousOn_beta053 k ha hb).mul ((continuousOn_const.mul hz).mul hzd)

/-! ### 4. The interval-integrability suppliers the parent consumes.

On `a ≤ b` we have `Set.uIcc a b = Set.Icc a b` (`Set.uIcc_of_le`), which is exactly
what `ContinuousOn.intervalIntegrable_of_Icc` packages; each supplier below is that
lemma applied to the matching continuity statement of section 3. -/

theorem intervalIntegrable_energy053 {a b : ℝ} {z zd : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (hz : ContinuousOn z (Set.Icc a b)) (hzd : ContinuousOn zd (Set.Icc a b)) :
    IntervalIntegrable (energy053 z zd) MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_energy053 ha hb hz hzd)

theorem intervalIntegrable_shiftSq053 (k : ℝ) {a b : ℝ} {z zd : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (hz : ContinuousOn z (Set.Icc a b)) (hzd : ContinuousOn zd (Set.Icc a b)) :
    IntervalIntegrable (fun h => p053 h * (zd h - alpha053 k h * z h) ^ 2)
      MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_shiftSq053 k ha hb hz hzd)

theorem intervalIntegrable_potential053 (k : ℝ) {a b : ℝ} {z : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (hz : ContinuousOn z (Set.Icc a b)) :
    IntervalIntegrable (fun h => lambda053 k h * (z h) ^ 2) MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_potential053 k ha hb hz)

theorem intervalIntegrable_residual053 (k : ℝ) {a b : ℝ} {z zd : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (hz : ContinuousOn z (Set.Icc a b)) (hzd : ContinuousOn zd (Set.Icc a b)) :
    IntervalIntegrable (residual053 k z zd) MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_residual053 k ha hb hz hzd)

theorem intervalIntegrable_boundaryDeriv053 (k : ℝ) {a b : ℝ} {z zd : ℝ → ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b < 1) (hz : ContinuousOn z (Set.Icc a b))
    (hzd : ContinuousOn zd (Set.Icc a b)) :
    IntervalIntegrable (boundaryDeriv053 k z zd) MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_boundaryDeriv053 k ha hb hz hzd)

/-- The residual integrand really does split as the sum of the two suppliers above;
    recorded so the parent may rewrite before splitting the integral. -/
theorem residual_eq_add053 (k : ℝ) (z zd : ℝ → ℝ) :
    residual053 k z zd =
      fun h => p053 h * (zd h - alpha053 k h * z h) ^ 2 + lambda053 k h * (z h) ^ 2 := rfl

/-! ### 5. Literal FTC API probe.

Pinned Mathlib, `Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean:1134`:

`theorem intervalIntegral.integral_eq_sub_of_hasDerivAt`
`  (hderiv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)`
`  (hint : IntervalIntegrable f' volume a b) : ∫ y in a..b, f' y = f b - f a`

The two theorems below restate that type in the exact form this packet relies on and
close it by applying the lemma, so the signature is kernel-checked, not quoted. -/

#check @intervalIntegral.integral_eq_sub_of_hasDerivAt

theorem ftc_api_probe053 {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' MeasureTheory.volume a b) :
    ∫ y in a..b, f' y = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- The packet-shaped instance: the boundary term of the Picone identity integrates to its
    endpoint difference.  Hypothesis-only, so it does not presuppose lane A's derivative. -/
theorem ftc_boundary_probe053 (k : ℝ) {a b : ℝ} {z zd : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (boundary053 k z) (boundaryDeriv053 k z zd x) x)
    (hint : IntervalIntegrable (boundaryDeriv053 k z zd) MeasureTheory.volume a b) :
    ∫ y in a..b, boundaryDeriv053 k z zd y = boundary053 k z b - boundary053 k z a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-! ### 6. Non-vacuity: a concrete profile satisfying every hypothesis of section 4. -/

theorem sample_hyps053 : (0 : ℝ) < 1 / 3 ∧ (1 : ℝ) / 3 ≤ 2 / 3 ∧ (2 : ℝ) / 3 < 1 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

theorem sample_continuousOn_z053 :
    ContinuousOn (fun t : ℝ => t ^ 2) (Set.Icc ((1 : ℝ) / 3) (2 / 3)) :=
  (continuous_pow 2).continuousOn

theorem sample_continuousOn_zd053 :
    ContinuousOn (fun t : ℝ => 2 * t) (Set.Icc ((1 : ℝ) / 3) (2 / 3)) :=
  (continuous_const.mul continuous_id).continuousOn

theorem nonzero_profile_integrable053 :
    IntervalIntegrable (energy053 (fun t : ℝ => t ^ 2) (fun t : ℝ => 2 * t))
      MeasureTheory.volume (1 / 3) (2 / 3) :=
  intervalIntegrable_energy053 (by norm_num) (by norm_num) (by norm_num)
    sample_continuousOn_z053 sample_continuousOn_zd053

/-- The same concrete profile at `k = 1` for the residual and the boundary derivative. -/
theorem nonzero_profile_residual_integrable053 :
    IntervalIntegrable (residual053 1 (fun t : ℝ => t ^ 2) (fun t : ℝ => 2 * t))
      MeasureTheory.volume (1 / 3) (2 / 3) :=
  intervalIntegrable_residual053 1 (by norm_num) (by norm_num) (by norm_num)
    sample_continuousOn_z053 sample_continuousOn_zd053

theorem nonzero_profile_boundaryDeriv_integrable053 :
    IntervalIntegrable (boundaryDeriv053 1 (fun t : ℝ => t ^ 2) (fun t : ℝ => 2 * t))
      MeasureTheory.volume (1 / 3) (2 / 3) :=
  intervalIntegrable_boundaryDeriv053 1 (by norm_num) (by norm_num) (by norm_num)
    sample_continuousOn_z053 sample_continuousOn_zd053

/-- Non-vacuity of the integrand itself: the energy density of this profile is nonzero
    at an interior point, so the suppliers above are not about the zero function. -/
theorem nonzero_profile_energy_ne_zero053 :
    energy053 (fun t : ℝ => t ^ 2) (fun t : ℝ => 2 * t) (1 / 2) ≠ 0 := by
  show p053 (1 / 2) * (2 * (1 / 2 : ℝ)) ^ 2 ≠ 0
  norm_num [p053]

end KWPicone053

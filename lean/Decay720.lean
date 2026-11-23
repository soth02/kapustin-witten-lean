import Join720
import EP45S1464
set_option autoImplicit false
namespace KWHBar720
open KWTargetApproximation KWMinimumTarget KWRootL1eAdapter247
open KWA3StaticSlices KWEnergyStepC3H2Model315
open KWEnergyStepC3H2Model315.EP45S1464

/-- Algebraic, rather than definitional, equality of the model arguments. -/
theorem model_argument (x w y : ℝ) :
    y * (x ^ 2 + w ^ 2) + 4 * y ^ 3 / 3 =
      y * (x ^ 2 + w ^ 2 + 4 / 3 * y ^ 2) := by ring

theorem scalar_coordinate (d : Data) (z : SpatialPoint) :
    U3 d (z 0) (z 1) (z 2) = U d (insertTime 0 z) := rfl

theorem model_coordinate (z : SpatialPoint) :
    KWScalarEnd124.u2 (z 0) (z 1) (z 2) = U2 (insertTime 0 z) := by
  rw [U2_insert]
  exact congrArg Real.log (model_argument (z 0) (z 1) (z 2))

theorem radius_coordinate (z : SpatialPoint) :
    KWScalarEnd124.rad (z 0) (z 1) (z 2) = KWEnergyStepC3S7Lean246.rad z := rfl

/-- No datum reconstruction: only the positivity needed to enlarge the amplitude. -/
theorem scalarDecay_of_hBar (d : Data) (ha : 0 < d.a) (h : HBar d) :
    ∃ A Rs : ℝ, 0 ≤ A ∧ 4 * d.a ≤ Rs ∧ ScalarDecay d A Rs := by
  obtain ⟨Rs, A, hRs, hb⟩ := h
  refine ⟨max A 0, Rs, le_max_right _ _, hRs, ?_⟩
  intro z hy hr
  have hRs0 : 0 ≤ Rs := le_trans (by positivity) hRs
  have hrad0 : 0 ≤ KWEnergyStepC3S7Lean246.rad z := Real.sqrt_nonneg _
  have hbound := hb (z 0) (z 1) (z 2) hy (by simpa only [radius_coordinate] using hr)
  rw [scalar_coordinate, model_coordinate, radius_coordinate] at hbound
  exact hbound.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left A 0) hRs0) hrad0)

/-- Literal 714 family and exactly the hDec binder of Main699. -/
theorem scalarDecay_family (d : Data) (hd : ValidData d) (hs : ScalarData d) :
    ∃ A Rs : ℝ, 0 ≤ A ∧ 4 * d.a ≤ Rs ∧ ScalarDecay d A Rs :=
  scalarDecay_of_hBar d hd.1 (hbar d hd hs)
end KWHBar720

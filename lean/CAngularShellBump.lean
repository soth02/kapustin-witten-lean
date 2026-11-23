import CAngularShellLift

/-! # Seventh batch: a concrete admissible `C^∞` bump

Mathlib's `ContDiffBump` centred at `3/2` with inner radius `1/4` and outer radius `1/2`:
smooth, values in `[0,1]`, equal to `1` on `[5/4, 7/4]`, support exactly `ball (3/2) (1/2) =
(1,2)`.  So the packet's concrete lifts `liftVLp shellBump_admissible` and
`liftDLp shellBump_admissible` have no unfilled existence premise. -/

noncomputable section

namespace KWAngularShellLift

open MeasureTheory Set Metric

/-- The concrete radial bump (a Mathlib `ContDiffBump`). -/
noncomputable def shellBump : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The concrete radial profile `η₀ : ℝ → ℝ`. -/
noncomputable def η₀ : ℝ → ℝ := fun r => shellBump r

theorem η₀_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀ := shellBump.contDiff

theorem shellBump_rOut : shellBump.rOut = 1 / 2 := rfl
theorem shellBump_rIn : shellBump.rIn = 1 / 4 := rfl

theorem η₀_support_subset (r : ℝ) (hr : η₀ r ≠ 0) : r ∈ Ioo (1:ℝ) 2 := by
  have hs : r ∈ Function.support shellBump := hr
  rw [shellBump.support_eq, Real.ball_eq_Ioo, shellBump_rOut] at hs
  simp only [mem_Ioo] at hs ⊢
  constructor <;> linarith [hs.1, hs.2]

theorem η₀_admissible : AdmissibleBump η₀ where
  continuous := shellBump.continuous
  support_subset := η₀_support_subset
  abs_le_one := fun r => abs_le.mpr ⟨by
    have := shellBump.nonneg' r
    show -1 ≤ shellBump r
    linarith, shellBump.le_one⟩
  nonzero := ⟨3 / 2, by
    show shellBump (3 / 2) ≠ 0
    rw [shellBump.one_of_mem_closedBall (mem_closedBall_self (by rw [shellBump_rIn]; norm_num))]
    exact one_ne_zero⟩

/-- The packet's concrete value lift, with no unfilled premise. -/
noncomputable def liftV₀ : Lp ℝ 2 KWAngularCarrier.σplus → Lp ℝ 2 KWA3SliceMeasure.spatialMeasure :=
  liftVLp η₀_admissible

/-- The packet's concrete derivative lift, with no unfilled premise. -/
noncomputable def liftD₀ : Lp ℝ 2 KWAngularCarrier.σplus → Lp ℝ 2 KWA3SliceMeasure.spatialMeasure :=
  liftDLp η₀_admissible

theorem cD_η₀_pos : 0 < cD η₀ := cD_pos η₀_admissible
theorem cV_η₀_pos : 0 < cV η₀ := cV_pos η₀_admissible

theorem norm_sq_liftD₀ (φ : Lp ℝ 2 KWAngularCarrier.σplus) : ‖liftD₀ φ‖ ^ 2 = cD η₀ * ‖φ‖ ^ 2 :=
  norm_sq_liftDLp η₀_admissible φ

theorem norm_sq_liftV₀ (φ : Lp ℝ 2 KWAngularCarrier.σplus) : ‖liftV₀ φ‖ ^ 2 = cV η₀ * ‖φ‖ ^ 2 :=
  norm_sq_liftVLp η₀_admissible φ

end KWAngularShellLift

#print axioms KWAngularShellLift.η₀_admissible
#print axioms KWAngularShellLift.η₀_smooth
#print axioms KWAngularShellLift.norm_sq_liftD₀
#print axioms KWAngularShellLift.cD_η₀_pos

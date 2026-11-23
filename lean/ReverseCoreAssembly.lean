import CoreSlotEnergy

/-! # Packet 023: scalar absorption — the three open inputs imply the core reverse bound

Pure real arithmetic on the slot energies, using the compiled slot bridge `A_normsq_split` and the bridges `E0_eq`, `EB_eq`.
**Conditional**: `DerivativeLowerBound c C0 C1`, `HardyBound H` and `CollarCauchy` are the explicit open suppliers; none is
proved here, none is assumed as an axiom, and the conclusion `CoreReverseBound (absorbConst c C0 C1 H)` is exactly the
frozen open predicate with the explicit constant `(2*(1+H)/c) * max 1 (C0 + C1^2*H/(2*c))` of the plan card. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWReverseCore

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWAngularCoreUnique KWCRadialInterface KWCRadialQuadratic KWCRadialEstimate
open KWAngularCoreSymmetry KWAngularCoreEnergy
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- The explicit absorption constant of the plan card. -/
def absorbConst (c C0 C1 H : ℝ) : ℝ := (2 * (1 + H) / c) * max 1 (C0 + C1 ^ 2 * H / (2 * c))

theorem absorbConst_nonneg {c C0 C1 H : ℝ} (hc : 0 < c) (hH : 0 ≤ H) : 0 ≤ absorbConst c C0 C1 H :=
  mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _))

/-- Weighted Young step: `C1·√(Eh·E0) ≤ (c/2)·Eg + (C1²H/(2c))·E0` when `Eh ≤ H·Eg`. -/
theorem young_step {c C1 H Eg E0 Eh : ℝ} (hc : 0 < c) (hC1 : 0 ≤ C1) (hH : 0 ≤ H) (hEg : 0 ≤ Eg) (hE0 : 0 ≤ E0)
    (hEh : 0 ≤ Eh) (hhardy : Eh ≤ H * Eg) :
    C1 * Real.sqrt (Eh * E0) ≤ (c / 2) * Eg + (C1 ^ 2 * H / (2 * c)) * E0 := by
  have hs0 : 0 ≤ Real.sqrt (Eh * E0) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (Eh * E0) ^ 2 = Eh * E0 := Real.sq_sqrt (mul_nonneg hEh hE0)
  have hle : Eh * E0 ≤ H * Eg * E0 := mul_le_mul_of_nonneg_right hhardy hE0
  have key : (2 * c * C1 * Real.sqrt (Eh * E0)) ^ 2 ≤ (c ^ 2 * Eg + C1 ^ 2 * H * E0) ^ 2 := by
    have h1 : (2 * c * C1 * Real.sqrt (Eh * E0)) ^ 2 = 4 * c ^ 2 * C1 ^ 2 * (Eh * E0) := by
      rw [show (2 * c * C1 * Real.sqrt (Eh * E0)) ^ 2 = 4 * c ^ 2 * C1 ^ 2 * Real.sqrt (Eh * E0) ^ 2 by ring, hs2]
    have h2 : 4 * c ^ 2 * C1 ^ 2 * (Eh * E0) ≤ 4 * c ^ 2 * C1 ^ 2 * (H * Eg * E0) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h3 : 4 * c ^ 2 * C1 ^ 2 * (H * Eg * E0) ≤ (c ^ 2 * Eg + C1 ^ 2 * H * E0) ^ 2 := by
      nlinarith [sq_nonneg (c ^ 2 * Eg - C1 ^ 2 * H * E0)]
    linarith
  have hR : 0 ≤ c ^ 2 * Eg + C1 ^ 2 * H * E0 := by positivity
  have hL : 0 ≤ 2 * c * C1 * Real.sqrt (Eh * E0) := by positivity
  have habs : 2 * c * C1 * Real.sqrt (Eh * E0) ≤ c ^ 2 * Eg + C1 ^ 2 * H * E0 := by
    have h := Real.sqrt_le_sqrt key
    rwa [Real.sqrt_sq hL, Real.sqrt_sq hR] at h
  have h2c : 0 < 2 * c := by positivity
  have hrw : C1 * Real.sqrt (Eh * E0) = (2 * c * C1 * Real.sqrt (Eh * E0)) / (2 * c) := by
    field_simp; ring
  rw [hrw, div_le_iff₀ h2c]
  have hrhs : ((c / 2) * Eg + (C1 ^ 2 * H / (2 * c)) * E0) * (2 * c) = c ^ 2 * Eg + C1 ^ 2 * H * E0 := by
    field_simp; ring
  rw [hrhs]; exact habs

/-- **Conditional core reverse bound.**  The three explicit open inputs, with `c > 0`, `C0, C1, H ≥ 0`, give the frozen
predicate with the explicit constant.  The hypotheses are visible suppliers, not discharged. -/
theorem coreReverseBound_of_inputs {c C0 C1 H : ℝ} (hc : 0 < c) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hH : 0 ≤ H)
    (h1 : DerivativeLowerBound c C0 C1) (h2 : HardyBound H) (h3 : CollarCauchy) :
    CoreReverseBound (absorbConst c C0 C1 H) := by
  intro v hv r hr
  rw [A_normsq_split hv hr, EB_eq hv hr, E0_eq hv hr]
  have hEg := Egrad_nonneg v r
  have hE0 := E0_nonneg hv hr
  have hEB := EB_nonneg hv hr
  have hEh := Ehardy_nonneg v r
  have hlow := h1 hv hr
  have hhardy := h2 hv hr
  have hcs := h3 hv hr
  have hy := young_step hc hC1 hH hEg hE0 hEh hhardy
  have hcol : C1 * Ecollar v r ≤ (c / 2) * Egrad v r + (C1 ^ 2 * H / (2 * c)) * E0 v r :=
    (mul_le_mul_of_nonneg_left hcs hC1).trans hy
  have hK0 : 0 ≤ C0 + C1 ^ 2 * H / (2 * c) := by positivity
  have hmain : (c / 2) * Egrad v r ≤ EB v r + (C0 + C1 ^ 2 * H / (2 * c)) * E0 v r := by linarith
  have h2c : 0 < 2 / c := by positivity
  have hEgK : Egrad v r ≤ (2 / c) * (EB v r + (C0 + C1 ^ 2 * H / (2 * c)) * E0 v r) := by
    have h := mul_le_mul_of_nonneg_left hmain h2c.le
    have hid : (2 / c) * ((c / 2) * Egrad v r) = Egrad v r := by
      rw [← mul_assoc, div_mul_div_comm, mul_comm (2 : ℝ) c, div_self (by positivity), one_mul]
    calc Egrad v r = (2 / c) * ((c / 2) * Egrad v r) := hid.symm
      _ ≤ (2 / c) * (EB v r + (C0 + C1 ^ 2 * H / (2 * c)) * E0 v r) := h
  have hmax1 : 1 ≤ max 1 (C0 + C1 ^ 2 * H / (2 * c)) := le_max_left _ _
  have hmaxK : C0 + C1 ^ 2 * H / (2 * c) ≤ max 1 (C0 + C1 ^ 2 * H / (2 * c)) := le_max_right _ _
  have hM0 : 0 ≤ max 1 (C0 + C1 ^ 2 * H / (2 * c)) := le_trans zero_le_one hmax1
  have hstep : EB v r + (C0 + C1 ^ 2 * H / (2 * c)) * E0 v r
      ≤ max 1 (C0 + C1 ^ 2 * H / (2 * c)) * (EB v r + E0 v r) := by
    nlinarith [mul_le_mul_of_nonneg_right hmax1 hEB, mul_le_mul_of_nonneg_right hmaxK hE0]
  calc Egrad v r + Ehardy v r ≤ (1 + H) * Egrad v r := by nlinarith
    _ ≤ (1 + H) * ((2 / c) * (EB v r + (C0 + C1 ^ 2 * H / (2 * c)) * E0 v r)) :=
        mul_le_mul_of_nonneg_left hEgK (by positivity)
    _ ≤ (1 + H) * ((2 / c) * (max 1 (C0 + C1 ^ 2 * H / (2 * c)) * (EB v r + E0 v r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep h2c.le) (by positivity)
    _ = absorbConst c C0 C1 H * (EB v r + E0 v r) := by unfold absorbConst; ring

/-- Existence form of the same conditional statement. -/
theorem exists_coreReverseBound_of_inputs {c C0 C1 H : ℝ} (hc : 0 < c) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hH : 0 ≤ H)
    (h1 : DerivativeLowerBound c C0 C1) (h2 : HardyBound H) (h3 : CollarCauchy) :
    ∃ CZ : ℝ, 0 ≤ CZ ∧ CoreReverseBound CZ :=
  ⟨_, absorbConst_nonneg hc hH, coreReverseBound_of_inputs hc hC0 hC1 hH h1 h2 h3⟩

end KWReverseCore

#print axioms KWReverseCore.coreReverseBound_of_inputs
#print axioms KWReverseCore.exists_coreReverseBound_of_inputs

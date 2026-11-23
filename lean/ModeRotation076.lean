/-
Packet 076 parent module: the DISCLOSED mode law read at the rotated point.

Everything here is a consequence of the accepted `KWActual070.ModeOneTrace070`
hypothesis and the accepted 066 identification `Xi066 = Uc066 · e^{iφ}`.  No new
covariance, isometry, orthogonality, derivative transport or density statement is
assumed.  The only new content is the *phase-mixed* presentation of the rotated
real pair and the actual value output at the rotated sphere point.
-/
import RotationInterface076

set_option autoImplicit false

noncomputable section

namespace KWModeRot076

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWPole066 KWGlobal067
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

open KWDeriv075 KWRot076

/-! ## 1. The two phase-mixed real coordinates -/

/-- The real part of the charge-one rotation law, in real coordinates. -/
noncomputable def uPhi076 (φ : ℝ) (u v : Fin 24 → ℝ) : Fin 24 → ℝ :=
  fun j => Real.cos φ * U065 φ u j - Real.sin φ * U065 φ v j

/-- The imaginary part of the charge-one rotation law, in real coordinates. -/
noncomputable def vPhi076 (φ : ℝ) (u v : Fin 24 → ℝ) : Fin 24 → ℝ :=
  fun j => Real.sin φ * U065 φ u j + Real.cos φ * U065 φ v j

@[simp] theorem uPhi076_zero (u v : Fin 24 → ℝ) : uPhi076 0 u v = u := by
  funext j; simp [uPhi076, U065]

@[simp] theorem vPhi076_zero (u v : Fin 24 → ℝ) : vPhi076 0 u v = v := by
  funext j; simp [vPhi076, U065]

/-! ## 2. Real and imaginary parts of the accepted pole reconstruction -/

theorem Xi066_re076 (φ : ℝ) (z : Fin 24 → ℂ) (j : Fin 24) :
    (Xi066 φ z j).re = uPhi076 φ (re066 z) (im066 z) j := by
  rw [congrFun (Xi066_eq_finite066 φ z) j]
  simp only [uPhi076, Uc066, complexify066, Phase066_eq066, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem Xi066_im076 (φ : ℝ) (z : Fin 24 → ℂ) (j : Fin 24) :
    (Xi066 φ z j).im = vPhi076 φ (re066 z) (im066 z) j := by
  rw [congrFun (Xi066_eq_finite066 φ z) j]
  simp only [vPhi076, Uc066, complexify066, Phase066_eq066, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-! ## 3. The mode law at the rotated meridian point -/

theorem mode_at_w076 (vR vI : SliceCorrection) (r : ℝ)
    (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    X070 vR vI r (rot070 φ (meridian070 h))
      = Xi066 φ (X070 vR vI r (meridian070 h)) :=
  hm (meridian070 h) (KWDeriv075.meridian_unit hh0 hh1) (by simpa using hh0) φ

/-- The 24 actual real coefficients of the FIRST field at the rotated point. -/
theorem rotated_coeff076_R (vR vI : SliceCorrection) (r : ℝ)
    (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (j : Fin 24) :
    sliceCoefficient vR (fun i => r * rot070 φ (meridian070 h) i) (slot070 j)
      = uPhi076 φ (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h) j := by
  have hEq : X070 vR vI r (rot070 φ (meridian070 h)) j
      = Xi066 φ (X070 vR vI r (meridian070 h)) j :=
    congrFun (mode_at_w076 vR vI r hm hh0 hh1 φ) j
  have hre : (X070 vR vI r (rot070 φ (meridian070 h)) j).re
      = sliceCoefficient vR (fun i => r * rot070 φ (meridian070 h) i) (slot070 j) := by
    rw [X070_apply]; simp
  rw [← hre, hEq, Xi066_re076]
  rfl

/-- The 24 actual real coefficients of the SECOND field at the rotated point. -/
theorem rotated_coeff076_I (vR vI : SliceCorrection) (r : ℝ)
    (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (j : Fin 24) :
    sliceCoefficient vI (fun i => r * rot070 φ (meridian070 h) i) (slot070 j)
      = vPhi076 φ (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h) j := by
  have hEq : X070 vR vI r (rot070 φ (meridian070 h)) j
      = Xi066 φ (X070 vR vI r (meridian070 h)) j :=
    congrFun (mode_at_w076 vR vI r hm hh0 hh1 φ) j
  have him : (X070 vR vI r (rot070 φ (meridian070 h)) j).im
      = sliceCoefficient vI (fun i => r * rot070 φ (meridian070 h) i) (slot070 j) := by
    rw [X070_apply]; simp
  rw [← him, hEq, Xi066_im076]
  rfl

/-! ## 4. The ACTUAL value output at the rotated sphere point -/

/-- The generic slot reading of `valueOutput` at `w076`; no mode law is used. -/
theorem actual_value076 (v : SliceCorrection) (r : ℝ) {h : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    valueOutput v r (w076 hh0 hh1 φ)
      = lift073 (fun j : Fin 24 =>
          sliceCoefficient v (fun i => r * rot070 φ (meridian070 h) i) (slot070 j)) := by
  symm
  rw [lift073_eq_iff]
  intro j
  rw [valueOutput_apply, polarR_w076]

/-- **The rotated value law for the first field.** -/
theorem rotated_value076_R (vR vI : SliceCorrection) (r : ℝ)
    (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    valueOutput vR r (w076 hh0 hh1 φ)
      = lift073 (uPhi076 φ (u067 (traceProfile070 vR vI r) h)
          (v067 (traceProfile070 vR vI r) h)) := by
  rw [actual_value076 vR r hh0 hh1 φ]
  exact lift073_ext (fun j => rotated_coeff076_R vR vI r hm hh0 hh1 φ j)

/-- **The rotated value law for the second field.** -/
theorem rotated_value076_I (vR vI : SliceCorrection) (r : ℝ)
    (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    valueOutput vI r (w076 hh0 hh1 φ)
      = lift073 (vPhi076 φ (u067 (traceProfile070 vR vI r) h)
          (v067 (traceProfile070 vR vI r) h)) := by
  rw [actual_value076 vI r hh0 hh1 φ]
  exact lift073_ext (fun j => rotated_coeff076_I vR vI r hm hh0 hh1 φ j)

/-! ## 5. The rotated HEIGHT trace, as a function of height on the whole chart -/

/-- The rotated height trace of the first field's slot `j` is the phase-mixed profile.
This is an equality of functions of `t` on the OPEN interval `(0,1)` only; it is not an
ambient identity, and it is exactly what may later be differentiated in height. -/
theorem H076_trace_R (vR vI : SliceCorrection) (r : ℝ)
    (hm : ModeOneTrace070 vR vI r) (φ : ℝ) (j : Fin 24) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    H076 (fun z => sliceCoefficient vR z (slot070 j)) r φ t
      = uPhi076 φ (u067 (traceProfile070 vR vI r) t) (v067 (traceProfile070 vR vI r) t) j :=
  rotated_coeff076_R vR vI r hm ht0 ht1 φ j

theorem H076_trace_I (vR vI : SliceCorrection) (r : ℝ)
    (hm : ModeOneTrace070 vR vI r) (φ : ℝ) (j : Fin 24) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    H076 (fun z => sliceCoefficient vI z (slot070 j)) r φ t
      = vPhi076 φ (u067 (traceProfile070 vR vI r) t) (v067 (traceProfile070 vR vI r) t) j :=
  rotated_coeff076_I vR vI r hm ht0 ht1 φ j

end KWModeRot076

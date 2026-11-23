/-
Packet 076 parent module: the ALL-ANGLE azimuthal derivative of the actual slot
coefficients at the rotated meridian point.

This differentiates the disclosed mode law in the azimuth `θ` at an ARBITRARY angle
`φ`, not only at `φ = 0`.  The flow factor is the accepted 066 all-angle derivative
`hasDerivAt_Uc066_coord066`; nothing about the matrix exponential is reproved.  The
result has exactly the same shape as the accepted 075 meridian case with the real
pair `(u, v)` replaced by the phase-mixed pair `(uPhi076 φ u v, vPhi076 φ u v)`.

Sign control (PI-003/022): the winding is POSITIVE.  The imaginary-part derivative is
`J065 V + U`, not `J065 V - U`; a norm-only check cannot distinguish the two, since
they have equal norms whenever `⟪J065 V, U⟫ = 0`.
-/
import ModeRotation076

set_option autoImplicit false

noncomputable section

namespace KWModeDeriv076

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWPole066 KWGlobal067
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

open KWDeriv075 KWRot076 KWModeRot076

/-! ## 1. The phase factor at an arbitrary angle -/

theorem Xi066_eq_smul076 (φ : ℝ) (z : Fin 24 → ℂ) :
    Xi066 φ z = Phase066 φ • Uc066 φ z := by
  funext i
  rw [congrFun (Xi066_eq_finite066 φ z) i]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem hasDerivAt_Phase076 (φ : ℝ) :
    HasDerivAt (fun θ : ℝ => Phase066 θ) (Complex.I * Phase066 φ) φ := by
  have hc : HasDerivAt (fun x : ℝ => ((Real.cos x : ℝ) : ℂ)) ((-Real.sin φ : ℝ) : ℂ) φ :=
    (Real.hasDerivAt_cos φ).ofReal_comp
  have hs : HasDerivAt (fun x : ℝ => ((Real.sin x : ℝ) : ℂ)) ((Real.cos φ : ℝ) : ℂ) φ :=
    (Real.hasDerivAt_sin φ).ofReal_comp
  have h := hc.add (hs.mul_const Complex.I)
  have hfun : (fun θ : ℝ => Phase066 θ)
      = fun x : ℝ => ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I :=
    funext Phase066_eq066
  have hval : ((-Real.sin φ : ℝ) : ℂ) + ((Real.cos φ : ℝ) : ℂ) * Complex.I
      = Complex.I * Phase066 φ := by
    rw [Phase066_eq066]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [hfun, ← hval]
  exact h

/-! ## 2. The all-angle complex azimuthal derivative -/

theorem hasDerivAt_Xi076 (z : Fin 24 → ℂ) (j : Fin 24) (φ : ℝ) :
    HasDerivAt (fun θ : ℝ => Xi066 θ z j)
      (Jc066 (Xi066 φ z) j + Xi066 φ z j * Complex.I) φ := by
  have hU : HasDerivAt (fun θ : ℝ => Uc066 θ z j) (Jc066 (Uc066 φ z) j) φ :=
    hasDerivAt_Uc066_coord066 φ z j
  have h : HasDerivAt (fun θ : ℝ => Uc066 θ z j * Phase066 θ)
      (Jc066 (Uc066 φ z) j * Phase066 φ + Uc066 φ z j * (Complex.I * Phase066 φ)) φ :=
    hU.mul (hasDerivAt_Phase076 φ)
  have hval : Jc066 (Uc066 φ z) j * Phase066 φ + Uc066 φ z j * (Complex.I * Phase066 φ)
      = Jc066 (Xi066 φ z) j + Xi066 φ z j * Complex.I := by
    rw [Xi066_eq_smul076, Jc066_smul_complex066]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hfun : (fun θ : ℝ => Xi066 θ z j) = fun θ : ℝ => Uc066 θ z j * Phase066 θ :=
    funext fun θ => congrFun (Xi066_eq_finite066 θ z) j
  rw [hfun, ← hval]
  exact h

/-! ## 3. Real and imaginary parts -/

theorem hasDerivAt_re076 {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t).re) f'.re x := by
  have h2 : HasDerivAt (fun t : ℝ => Complex.reCLM (f t)) (Complex.reCLM f') x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  simpa only [Complex.reCLM_apply] using h2

theorem hasDerivAt_im076 {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t).im) f'.im x := by
  have h2 : HasDerivAt (fun t : ℝ => Complex.imCLM (f t)) (Complex.imCLM f') x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  simpa only [Complex.imCLM_apply] using h2

theorem hasDerivAt_Xi_re076 (z : Fin 24 → ℂ) (j : Fin 24) (φ : ℝ) :
    HasDerivAt (fun θ : ℝ => (Xi066 θ z j).re)
      (J065 (re066 (Xi066 φ z)) j - im066 (Xi066 φ z) j) φ := by
  have h := hasDerivAt_re076 (hasDerivAt_Xi076 z j φ)
  have hJ : (Jc066 (Xi066 φ z) j).re = J065 (re066 (Xi066 φ z)) j :=
    congrFun (Jc066_re066 (Xi066 φ z)) j
  have hval : (Jc066 (Xi066 φ z) j + Xi066 φ z j * Complex.I).re
      = J065 (re066 (Xi066 φ z)) j - im066 (Xi066 φ z) j := by
    show (Jc066 (Xi066 φ z) j + Xi066 φ z j * Complex.I).re
      = J065 (re066 (Xi066 φ z)) j - (Xi066 φ z j).im
    rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, hJ]
    ring
  rwa [hval] at h

theorem hasDerivAt_Xi_im076 (z : Fin 24 → ℂ) (j : Fin 24) (φ : ℝ) :
    HasDerivAt (fun θ : ℝ => (Xi066 θ z j).im)
      (J065 (im066 (Xi066 φ z)) j + re066 (Xi066 φ z) j) φ := by
  have h := hasDerivAt_im076 (hasDerivAt_Xi076 z j φ)
  have hJ : (Jc066 (Xi066 φ z) j).im = J065 (im066 (Xi066 φ z)) j :=
    congrFun (Jc066_im066 (Xi066 φ z)) j
  have hval : (Jc066 (Xi066 φ z) j + Xi066 φ z j * Complex.I).im
      = J065 (im066 (Xi066 φ z)) j + re066 (Xi066 φ z) j := by
    show (Jc066 (Xi066 φ z) j + Xi066 φ z j * Complex.I).im
      = J065 (im066 (Xi066 φ z)) j + (Xi066 φ z j).re
    rw [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, hJ]
    ring
  rwa [hval] at h

/-! ## 4. The azimuthal trace IS the real / imaginary part of the mode law -/

theorem P076_eq_Xi_re076 (vR vI : SliceCorrection) (r : ℝ)
    (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (j : Fin 24) :
    P076 (fun z => sliceCoefficient vR z (slot070 j)) r h
      = fun θ : ℝ => (Xi066 θ (X070 vR vI r (meridian070 h)) j).re := by
  funext θ
  have hEq : X070 vR vI r (rot070 θ (meridian070 h)) j
      = Xi066 θ (X070 vR vI r (meridian070 h)) j :=
    congrFun (mode_at_w076 vR vI r hm hh0 hh1 θ) j
  have hre : (X070 vR vI r (rot070 θ (meridian070 h)) j).re
      = sliceCoefficient vR (fun i => r * rot070 θ (meridian070 h) i) (slot070 j) := by
    rw [X070_apply]; simp
  rw [← hEq, hre]
  rfl

theorem P076_eq_Xi_im076 (vR vI : SliceCorrection) (r : ℝ)
    (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (j : Fin 24) :
    P076 (fun z => sliceCoefficient vI z (slot070 j)) r h
      = fun θ : ℝ => (Xi066 θ (X070 vR vI r (meridian070 h)) j).im := by
  funext θ
  have hEq : X070 vR vI r (rot070 θ (meridian070 h)) j
      = Xi066 θ (X070 vR vI r (meridian070 h)) j :=
    congrFun (mode_at_w076 vR vI r hm hh0 hh1 θ) j
  have him : (X070 vR vI r (rot070 θ (meridian070 h)) j).im
      = sliceCoefficient vI (fun i => r * rot070 θ (meridian070 h) i) (slot070 j) := by
    rw [X070_apply]; simp
  rw [← hEq, him]
  rfl

/-! ## 5. The parent target: the ALL-ANGLE azimuthal trace derivatives -/

theorem reXi_eq_uPhi076 (vR vI : SliceCorrection) (r : ℝ) (h φ : ℝ) :
    re066 (Xi066 φ (X070 vR vI r (meridian070 h)))
      = uPhi076 φ (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h) := by
  funext j
  exact Xi066_re076 φ (X070 vR vI r (meridian070 h)) j

theorem imXi_eq_vPhi076 (vR vI : SliceCorrection) (r : ℝ) (h φ : ℝ) :
    im066 (Xi066 φ (X070 vR vI r (meridian070 h)))
      = vPhi076 φ (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h) := by
  funext j
  exact Xi066_im076 φ (X070 vR vI r (meridian070 h)) j

/-- **Parent azimuthal target (first field).**  Positive winding, arbitrary angle. -/
theorem rotated_azimuth_deriv076_R (vR vI : SliceCorrection) (r : ℝ)
    (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (j : Fin 24) :
    HasDerivAt (P076 (fun z => sliceCoefficient vR z (slot070 j)) r h)
      (J065 (uPhi076 φ (u067 (traceProfile070 vR vI r) h)
                       (v067 (traceProfile070 vR vI r) h)) j
        - vPhi076 φ (u067 (traceProfile070 vR vI r) h)
                    (v067 (traceProfile070 vR vI r) h) j) φ := by
  rw [P076_eq_Xi_re076 vR vI r hm hh0 hh1 j, ← reXi_eq_uPhi076 vR vI r h φ,
    ← imXi_eq_vPhi076 vR vI r h φ]
  exact hasDerivAt_Xi_re076 (X070 vR vI r (meridian070 h)) j φ

/-- **Parent azimuthal target (second field).**  Positive winding, arbitrary angle. -/
theorem rotated_azimuth_deriv076_I (vR vI : SliceCorrection) (r : ℝ)
    (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (j : Fin 24) :
    HasDerivAt (P076 (fun z => sliceCoefficient vI z (slot070 j)) r h)
      (J065 (vPhi076 φ (u067 (traceProfile070 vR vI r) h)
                       (v067 (traceProfile070 vR vI r) h)) j
        + uPhi076 φ (u067 (traceProfile070 vR vI r) h)
                    (v067 (traceProfile070 vR vI r) h) j) φ := by
  rw [P076_eq_Xi_im076 vR vI r hm hh0 hh1 j, ← reXi_eq_uPhi076 vR vI r h φ,
    ← imXi_eq_vPhi076 vR vI r h φ]
  exact hasDerivAt_Xi_im076 (X070 vR vI r (meridian070 h)) j φ

end KWModeDeriv076

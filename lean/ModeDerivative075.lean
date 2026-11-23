/-
Packet 075 lane B: the AZIMUTHAL derivative of the actual 24 slot coefficients.

Given the disclosed selected-mode hypothesis `KWActual070.ModeOneTrace070` this module
differentiates, at `phi = 0`, the two real slot-coefficient curves
`phi |-> sliceCoefficient v (r * rot070 phi (meridian070 h)) (slot070 j)`
and identifies the two derivatives with the accepted profile data
`J065 u - v` and `J065 v + u` at the meridian height `h`, where
`u = u067 (traceProfile070 vR vI r) h` and `v = v067 (traceProfile070 vR vI r) h`.

Nothing is reproved about the matrix exponential or the all-angle flow: the accepted
066 lemmas `hasDerivAt_Uc066_coord066`, `Uc066_zero066` and `Xi066_eq_finite066` supply
the flow factor, and `Jc066_re066` / `Jc066_im066` supply the real presentation of the
literal generator.  The only new analysis is the product rule with the phase
`Phase066 phi = exp (i phi)` and the extraction of real/imaginary parts.

Sign control (PI-003/022): the winding is POSITIVE.  On the real vector `z = e0` the
imaginary-part derivative at slot `0` is `+ u 0 = +1`, while `J065 e0 = -e21` has a
vanishing slot-0 entry; the opposite winding would give `-1` there.  A norm-only check
cannot see this, since the two candidate derivatives have equal norms.
-/
import DerivativeInterface075

set_option autoImplicit false

noncomputable section

namespace KWLaneB075

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWPole066 KWGlobal067
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The phase factor -/

theorem Phase066_zero075 : Phase066 (0 : ℝ) = 1 := by
  simp [Phase066]

/-- `phi |-> e^{i phi}` has value `1` and derivative `i` at `0`. -/
theorem hasDerivAt_Phase075 : HasDerivAt (fun φ : ℝ => Phase066 φ) Complex.I 0 := by
  have hc : HasDerivAt (fun x : ℝ => ((Real.cos x : ℝ) : ℂ)) ((-Real.sin 0 : ℝ) : ℂ) 0 :=
    (Real.hasDerivAt_cos 0).ofReal_comp
  have hs : HasDerivAt (fun x : ℝ => ((Real.sin x : ℝ) : ℂ)) ((Real.cos 0 : ℝ) : ℂ) 0 :=
    (Real.hasDerivAt_sin 0).ofReal_comp
  have h : HasDerivAt (fun x : ℝ => ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I)
      (((-Real.sin 0 : ℝ) : ℂ) + ((Real.cos 0 : ℝ) : ℂ) * Complex.I) 0 :=
    hc.add (hs.mul_const Complex.I)
  have hval : ((-Real.sin 0 : ℝ) : ℂ) + ((Real.cos 0 : ℝ) : ℂ) * Complex.I = Complex.I := by
    simp
  rw [hval] at h
  have hfun : (fun φ : ℝ => Phase066 φ)
      = fun x : ℝ => ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I :=
    funext Phase066_eq066
  rw [hfun]
  exact h

/-! ## 2. The complex azimuthal derivative of the pole reconstruction -/

/-- Product rule on `Xi066 phi z i = Uc066 phi z i * e^{i phi}` at `phi = 0`. -/
theorem hasDerivAt_Xi075 (z : Fin 24 → ℂ) (j : Fin 24) :
    HasDerivAt (fun φ : ℝ => Xi066 φ z j) (Jc066 z j + z j * Complex.I) 0 := by
  have hU : HasDerivAt (fun θ : ℝ => Uc066 θ z j) (Jc066 z j) 0 := by
    have h := hasDerivAt_Uc066_coord066 0 z j
    rwa [Uc066_zero066] at h
  have h : HasDerivAt (fun φ : ℝ => Uc066 φ z j * Phase066 φ)
      (Jc066 z j * Phase066 0 + Uc066 0 z j * Complex.I) 0 := hU.mul hasDerivAt_Phase075
  have hval : Jc066 z j * Phase066 0 + Uc066 0 z j * Complex.I
      = Jc066 z j + z j * Complex.I := by
    rw [Phase066_zero075, Uc066_zero066, mul_one]
  rw [hval] at h
  have hfun : (fun φ : ℝ => Xi066 φ z j) = fun φ : ℝ => Uc066 φ z j * Phase066 φ :=
    funext fun φ => congrFun (Xi066_eq_finite066 φ z) j
  rw [hfun]
  exact h

/-! ## 3. Real and imaginary parts of a complex derivative -/

theorem hasDerivAt_re075 {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t).re) f'.re x := by
  have h2 : HasDerivAt (fun t : ℝ => Complex.reCLM (f t)) (Complex.reCLM f') x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  simpa only [Complex.reCLM_apply] using h2

theorem hasDerivAt_im075 {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t).im) f'.im x := by
  have h2 : HasDerivAt (fun t : ℝ => Complex.imCLM (f t)) (Complex.imCLM f') x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  simpa only [Complex.imCLM_apply] using h2

/-- The real part: derivative `J065 u - v`. -/
theorem hasDerivAt_Xi_re075 (z : Fin 24 → ℂ) (j : Fin 24) :
    HasDerivAt (fun φ : ℝ => (Xi066 φ z j).re) (J065 (re066 z) j - im066 z j) 0 := by
  have h := hasDerivAt_re075 (hasDerivAt_Xi075 z j)
  have hJ : (Jc066 z j).re = J065 (re066 z) j := congrFun (Jc066_re066 z) j
  have hval : (Jc066 z j + z j * Complex.I).re = J065 (re066 z) j - im066 z j := by
    show (Jc066 z j + z j * Complex.I).re = J065 (re066 z) j - (z j).im
    rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, hJ]
    ring
  rwa [hval] at h

/-- The imaginary part: derivative `J065 v + u`. -/
theorem hasDerivAt_Xi_im075 (z : Fin 24 → ℂ) (j : Fin 24) :
    HasDerivAt (fun φ : ℝ => (Xi066 φ z j).im) (J065 (im066 z) j + re066 z j) 0 := by
  have h := hasDerivAt_im075 (hasDerivAt_Xi075 z j)
  have hJ : (Jc066 z j).im = J065 (im066 z) j := congrFun (Jc066_im066 z) j
  have hval : (Jc066 z j + z j * Complex.I).im = J065 (im066 z) j + re066 z j := by
    show (Jc066 z j + z j * Complex.I).im = J065 (im066 z) j + (z j).re
    rw [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, hJ]
    ring
  rwa [hval] at h

/-! ## 4. The mode hypothesis at the meridian point -/

theorem mode_at_meridian075 (vR vI : SliceCorrection) (r : ℝ)
    (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    X070 vR vI r (rot070 φ (meridian070 h))
      = Xi066 φ (X070 vR vI r (meridian070 h)) :=
  hm (meridian070 h) (KWDeriv075.meridian_unit hh0 hh1) (by simpa using hh0) φ

/-! ## 5. The lane B target -/

theorem mode_derivative075 (vR vI : SliceCorrection) (r : ℝ)
    (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    (∀ j : Fin 24, HasDerivAt
        (fun φ : ℝ => KWCSliceJets.sliceCoefficient vR
            (fun i => r * KWActual070.rot070 φ (KWActual070.meridian070 h) i)
            (KWActual070.slot070 j))
        (KWPole065.J065 (KWGlobal067.u067 (KWActual070.traceProfile070 vR vI r) h) j
           - KWGlobal067.v067 (KWActual070.traceProfile070 vR vI r) h j) 0)
  ∧ (∀ j : Fin 24, HasDerivAt
        (fun φ : ℝ => KWCSliceJets.sliceCoefficient vI
            (fun i => r * KWActual070.rot070 φ (KWActual070.meridian070 h) i)
            (KWActual070.slot070 j))
        (KWPole065.J065 (KWGlobal067.v067 (KWActual070.traceProfile070 vR vI r) h) j
           + KWGlobal067.u067 (KWActual070.traceProfile070 vR vI r) h j) 0) := by
  have hU : KWGlobal067.u067 (traceProfile070 vR vI r) h
      = re066 (X070 vR vI r (meridian070 h)) := rfl
  have hV : KWGlobal067.v067 (traceProfile070 vR vI r) h
      = im066 (X070 vR vI r (meridian070 h)) := rfl
  have hcoeffR : ∀ (φ : ℝ) (j : Fin 24),
      KWCSliceJets.sliceCoefficient vR (fun i => r * rot070 φ (meridian070 h) i) (slot070 j)
        = (Xi066 φ (X070 vR vI r (meridian070 h)) j).re := by
    intro φ j
    have hEq : X070 vR vI r (rot070 φ (meridian070 h)) j
        = Xi066 φ (X070 vR vI r (meridian070 h)) j :=
      congrFun (mode_at_meridian075 vR vI r hm hh0 hh1 φ) j
    have hre : (X070 vR vI r (rot070 φ (meridian070 h)) j).re
        = KWCSliceJets.sliceCoefficient vR
            (fun i => r * rot070 φ (meridian070 h) i) (slot070 j) := by
      rw [X070_apply]; simp
    rw [← hre, hEq]
  have hcoeffI : ∀ (φ : ℝ) (j : Fin 24),
      KWCSliceJets.sliceCoefficient vI (fun i => r * rot070 φ (meridian070 h) i) (slot070 j)
        = (Xi066 φ (X070 vR vI r (meridian070 h)) j).im := by
    intro φ j
    have hEq : X070 vR vI r (rot070 φ (meridian070 h)) j
        = Xi066 φ (X070 vR vI r (meridian070 h)) j :=
      congrFun (mode_at_meridian075 vR vI r hm hh0 hh1 φ) j
    have him : (X070 vR vI r (rot070 φ (meridian070 h)) j).im
        = KWCSliceJets.sliceCoefficient vI
            (fun i => r * rot070 φ (meridian070 h) i) (slot070 j) := by
      rw [X070_apply]; simp
    rw [← him, hEq]
  rw [hU, hV]
  constructor
  · intro j
    have hfun : (fun φ : ℝ => KWCSliceJets.sliceCoefficient vR
          (fun i => r * rot070 φ (meridian070 h) i) (slot070 j))
        = fun φ : ℝ => (Xi066 φ (X070 vR vI r (meridian070 h)) j).re :=
      funext fun φ => hcoeffR φ j
    rw [hfun]
    exact hasDerivAt_Xi_re075 (X070 vR vI r (meridian070 h)) j
  · intro j
    have hfun : (fun φ : ℝ => KWCSliceJets.sliceCoefficient vI
          (fun i => r * rot070 φ (meridian070 h) i) (slot070 j))
        = fun φ : ℝ => (Xi066 φ (X070 vR vI r (meridian070 h)) j).im :=
      funext fun φ => hcoeffI φ j
    rw [hfun]
    exact hasDerivAt_Xi_im075 (X070 vR vI r (meridian070 h)) j

end KWLaneB075

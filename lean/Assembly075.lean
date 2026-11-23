/-
Packet 075 parent assembly, stated CONDITIONALLY on the three supplier facts.

This module contains no derivative computation of its own: it is the substitution
that turns the three chain-rule / mode facts plus the accepted 074 algebra into the
actual pointwise density identity.  `ActualMeridian075` discharges every hypothesis
below from the compiled lane results, so the FINAL theorem carries none of them.
-/
import DerivativeInterface075

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWAssembly075

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv KWDeriv075
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

variable {vR vI : SliceCorrection} {r h : ℝ}

/-! ## 1. The profile coordinates ARE the actual meridian traces -/

theorem u067_eq075 (vR vI : SliceCorrection) (r : ℝ) (t : ℝ) (j : Fin 24) :
    KWGlobal067.u067 (traceProfile070 vR vI r) t j
      = F075 (fun z => sliceCoefficient vR z (slot070 j)) r t := by
  simp [KWGlobal067.u067, KWPole066.re066, traceProfile070, F075, X070_apply,
    Complex.add_re, Complex.mul_re]

theorem v067_eq075 (vR vI : SliceCorrection) (r : ℝ) (t : ℝ) (j : Fin 24) :
    KWGlobal067.v067 (traceProfile070 vR vI r) t j
      = F075 (fun z => sliceCoefficient vI z (slot070 j)) r t := by
  simp [KWGlobal067.v067, KWPole066.im066, traceProfile070, F075, X070_apply,
    Complex.add_im, Complex.mul_im]

theorem ud067_eq075 (vR vI : SliceCorrection) (r : ℝ) (t : ℝ) (j : Fin 24) :
    KWGlobal067.ud067 (traceProfile070 vR vI r) t j
      = deriv (F075 (fun z => sliceCoefficient vR z (slot070 j)) r) t := by
  have : (fun x : ℝ => KWGlobal067.u067 (traceProfile070 vR vI r) x j)
      = F075 (fun z => sliceCoefficient vR z (slot070 j)) r := by
    funext x; exact u067_eq075 vR vI r x j
  simp only [KWGlobal067.ud067, this]

theorem vd067_eq075 (vR vI : SliceCorrection) (r : ℝ) (t : ℝ) (j : Fin 24) :
    KWGlobal067.vd067 (traceProfile070 vR vI r) t j
      = deriv (F075 (fun z => sliceCoefficient vI z (slot070 j)) r) t := by
  have : (fun x : ℝ => KWGlobal067.v067 (traceProfile070 vR vI r) x j)
      = F075 (fun z => sliceCoefficient vI z (slot070 j)) r := by
    funext x; exact v067_eq075 vR vI r x j
  simp only [KWGlobal067.vd067, this]

/-! ## 2. A slot-wise angular derivative list is the lifted flat vector -/

theorem derivPart_lift075 (v : SliceCorrection) (r : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (jj : Fin 3) (c : ℝ) (g : Fin 24 → ℝ)
    (hg : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient v z (slot070 j)) (omega075 hh0 hh1) r jj
        = c * g j) :
    derivPart (angularOutput v r (omega075 hh0 hh1)) jj = c • lift073 g := by
  rw [← lift073_smul]
  refine ((lift073_eq_iff (fun j => c * g j)
    (derivPart (angularOutput v r (omega075 hh0 hh1)) jj)).mpr ?_).symm
  intro j
  exact (hg j).symm

/-! ## 3. The literal physical vector is the 073 vector -/

theorem W075_eq_WR073 (vR : SliceCorrection) (r : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (u v ud : Fin 24 → ℝ)
    (h0 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vR z (slot070 j)) (omega075 hh0 hh1) r 0
        = (-h * s075 h) * ud j)
    (h1 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vR z (slot070 j)) (omega075 hh0 hh1) r 1
        = (s075 h)⁻¹ * (J065 u j - v j))
    (h2 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vR z (slot070 j)) (omega075 hh0 hh1) r 2
        = (s075 h) ^ 2 * ud j)
    (hv : valueOutput vR r (omega075 hh0 hh1) = lift073 u) :
    W075 vR r (omega075 hh0 hh1) = WR073 h (s075 h) u v ud := by
  have hd0 := derivPart_lift075 vR r hh0 hh1 0 (-h * s075 h) ud h0
  have hd1 := derivPart_lift075 vR r hh0 hh1 1 (s075 h)⁻¹ (fun j => J065 u j - v j) h1
  have hd2 := derivPart_lift075 vR r hh0 hh1 2 ((s075 h) ^ 2) ud h2
  simp only [W075, KWSingular035.S, tangentialTerm, Fin.sum_univ_three,
    hd0, hd1, hd2, hv, omega075_coe, omega075_two, WR073]

theorem W075_eq_WI073 (vI : SliceCorrection) (r : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (u v vd : Fin 24 → ℝ)
    (h0 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vI z (slot070 j)) (omega075 hh0 hh1) r 0
        = (-h * s075 h) * vd j)
    (h1 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vI z (slot070 j)) (omega075 hh0 hh1) r 1
        = (s075 h)⁻¹ * (J065 v j + u j))
    (h2 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vI z (slot070 j)) (omega075 hh0 hh1) r 2
        = (s075 h) ^ 2 * vd j)
    (hv : valueOutput vI r (omega075 hh0 hh1) = lift073 v) :
    W075 vI r (omega075 hh0 hh1) = WI073 h (s075 h) u v vd := by
  have hd0 := derivPart_lift075 vI r hh0 hh1 0 (-h * s075 h) vd h0
  have hd1 := derivPart_lift075 vI r hh0 hh1 1 (s075 h)⁻¹ (fun j => J065 v j + u j) h1
  have hd2 := derivPart_lift075 vI r hh0 hh1 2 ((s075 h) ^ 2) vd h2
  simp only [W075, KWSingular035.S, tangentialTerm, Fin.sum_univ_three,
    hd0, hd1, hd2, hv, omega075_coe, omega075_two, WI073]

/-! ## 4. The density substitution -/

theorem density_of_vectors075 (vR vI : SliceCorrection) (r : ℝ) {h : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (u v ud vd : Fin 24 → ℝ)
    (hWR : W075 vR r (omega075 hh0 hh1) = WR073 h (s075 h) u v ud)
    (hWI : W075 vI r (omega075 hh0 hh1) = WI073 h (s075 h) u v vd)
    (hvR : valueOutput vR r (omega075 hh0 hh1) = lift073 u)
    (hvI : valueOutput vI r (omega075 hh0 hh1) = lift073 v) :
    physicalDensity075 vR vI r hh0 hh1 = meridian073 h (s075 h) u v ud vd := by
  simp only [physicalDensity075, E075, hWR, hWI, hvR, hvI, omega075_coe, meridian073]
  ring

/-! ## 5. The accepted 074 algebra, read on the actual profile -/

theorem density067_eq_meridian073 (vR vI : SliceCorrection) (r : ℝ) {h : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) :
    KWGlobal067.density067 (traceProfile070 vR vI r) h
      = meridian073 h (s075 h)
          (KWGlobal067.u067 (traceProfile070 vR vI r) h)
          (KWGlobal067.v067 (traceProfile070 vR vI r) h)
          (KWGlobal067.ud067 (traceProfile070 vR vI r) h)
          (KWGlobal067.vd067 (traceProfile070 vR vI r) h) :=
  KWMeridian074.meridian_density074 hh0 hh1 _ _ _ _

/-! ## 6. The conditional pointwise identity -/

/-- The whole substitution, conditional on the six actual angular-derivative slots and
the two actual value lifts.  `ActualMeridian075` discharges every hypothesis. -/
theorem conditional_meridian_density075 (vR vI : SliceCorrection) (r : ℝ) {h : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1)
    (hR0 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vR z (slot070 j)) (omega075 hh0 hh1) r 0
        = (-h * s075 h) * KWGlobal067.ud067 (traceProfile070 vR vI r) h j)
    (hR1 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vR z (slot070 j)) (omega075 hh0 hh1) r 1
        = (s075 h)⁻¹ * (J065 (KWGlobal067.u067 (traceProfile070 vR vI r) h) j
            - KWGlobal067.v067 (traceProfile070 vR vI r) h j))
    (hR2 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vR z (slot070 j)) (omega075 hh0 hh1) r 2
        = (s075 h) ^ 2 * KWGlobal067.ud067 (traceProfile070 vR vI r) h j)
    (hI0 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vI z (slot070 j)) (omega075 hh0 hh1) r 0
        = (-h * s075 h) * KWGlobal067.vd067 (traceProfile070 vR vI r) h j)
    (hI1 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vI z (slot070 j)) (omega075 hh0 hh1) r 1
        = (s075 h)⁻¹ * (J065 (KWGlobal067.v067 (traceProfile070 vR vI r) h) j
            + KWGlobal067.u067 (traceProfile070 vR vI r) h j))
    (hI2 : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient vI z (slot070 j)) (omega075 hh0 hh1) r 2
        = (s075 h) ^ 2 * KWGlobal067.vd067 (traceProfile070 vR vI r) h j)
    (hvR : valueOutput vR r (omega075 hh0 hh1)
        = lift073 (KWGlobal067.u067 (traceProfile070 vR vI r) h))
    (hvI : valueOutput vI r (omega075 hh0 hh1)
        = lift073 (KWGlobal067.v067 (traceProfile070 vR vI r) h)) :
    physicalDensity075 vR vI r hh0 hh1
      = KWGlobal067.density067 (traceProfile070 vR vI r) h := by
  rw [density067_eq_meridian073 vR vI r hh0 hh1]
  exact density_of_vectors075 vR vI r hh0 hh1 _ _ _ _
    (W075_eq_WR073 vR r hh0 hh1 _ _ _ hR0 hR1 hR2 hvR)
    (W075_eq_WI073 vI r hh0 hh1 _ _ _ hI0 hI1 hI2 hvI) hvR hvI

end KWAssembly075

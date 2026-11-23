/-
Packet 086, parent item 4b: the winding-`m` ACTUAL tangential rotation laws.

Faithful winding-`m` copy of the accepted charge-one lane
`KWLaneC077.T_omega077_R/I` and `KWLaneC077.T_cov077_R/I`
(`work/auto-kw-angular-077/agents/c/TangentialRotation077.lean`).  Nothing in the
route changes except the scalar phase: `Real.cos φ / Real.sin φ` become
`Real.cos ((m:ℝ)*φ) / Real.sin ((m:ℝ)*φ)`, and the azimuthal meridian coefficient
`J065 u - v` becomes `J065 u - (m:ℝ) * v`.

The two derivative laws are taken as EXPLICIT hypotheses `hA…`/`hB…` here
(hypothesis-first parent assembly); they are discharged from the packet-086
helper lanes A and B in `EnergyFinal086`.
-/
import IntegerDerivativeData086

set_option autoImplicit false

noncomputable section

namespace KWTanJoin086

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWSingular035B KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWPole066 KWGlobal067
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical
open KWDeriv075 KWAssembly075 KWRot076 KWModeRot076 KWActualRot076
open KWActualRot077 KWInteger084 KWIntPhys085 KWData086

/-! ## 0. Phase evaluation at `φ = 0` and the two lift transports -/

theorem Um086_zero (m : ℤ) (u v : Fin 24 → ℝ) : Um086 m 0 u v = u := by
  funext j; simp [Um086, U065]

theorem Vm086_zero (m : ℤ) (u v : Fin 24 → ℝ) : Vm086 m 0 u v = v := by
  funext j; simp [Vm086, U065]

theorem lift_Um086 (m : ℤ) (φ : ℝ) (u v : Fin 24 → ℝ) :
    lift073 (Um086 m φ u v)
      = UH076 φ (Real.cos ((m : ℝ) * φ) • lift073 u
          + (-Real.sin ((m : ℝ) * φ)) • lift073 v) := by
  rw [UH076_pairC085]
  rfl

theorem lift_Vm086 (m : ℤ) (φ : ℝ) (u v : Fin 24 → ℝ) :
    lift073 (Vm086 m φ u v)
      = UH076 φ (Real.sin ((m : ℝ) * φ) • lift073 u
          + Real.cos ((m : ℝ) * φ) • lift073 v) := by
  rw [UH076_pairD085]
  rfl

/-! ## 1. The two tangential terms at the accepted meridian point `omega075` -/

section Omega

variable {h : ℝ}

/-- Winding-`m` analogue of `KWLaneC077.T_omega077_R`. -/
theorem T_omega086_R (p : Pair084) (hp : PairCore084 p) (m : ℤ) (r : ℝ)
    (hh0 : 0 < h) (hh1 : h < 1)
    (hA : ∀ (φ : ℝ) (j : Fin 24),
      HasDerivAt (H076 (fun z => sliceCoefficient p.1 z (slot070 j)) r φ)
        (Um086 m φ (du086 p r h) (dv086 p r h) j) h)
    (hB : ∀ (φ : ℝ) (j : Fin 24),
      HasDerivAt (P076 (fun z => sliceCoefficient p.1 z (slot070 j)) r h)
        (J065 (Um086 m φ (uMer085 p r h) (vMer085 p r h)) j
          - (m : ℝ) * Vm086 m φ (uMer085 p r h) (vMer085 p r h) j) φ) :
    tangentialTerm (angularOutput p.1 r (omega075 hh0 hh1))
      = formAct (K 0) ((-h * s075 h) • lift073 (du086 p r h))
        + formAct (K 1) ((s075 h)⁻¹ • lift073
            (fun j => J065 (uMer085 p r h) j - (m : ℝ) * vMer085 p r h j))
        + formAct (K 2) ((s075 h ^ 2) • lift073 (du086 p r h)) := by
  have hT := KWLaneC077.tangential_w077 p.1 r hh0 hh1 0
    (fun j => KWActualMeridian075.smooth_coeff075 p.1 hp.1 j)
    (du086 p r h)
    (fun j => J065 (uMer085 p r h) j - (m : ℝ) * vMer085 p r h j)
    (fun j => by
      have := (hA 0 j).deriv
      rwa [Um086_zero] at this)
    (fun j => by
      have := (hB 0 j).deriv
      rwa [Um086_zero, Vm086_zero] at this)
  simpa [w076_at_zero hh0 hh1] using hT

/-- Winding-`m` analogue of `KWLaneC077.T_omega077_I`. -/
theorem T_omega086_I (p : Pair084) (hp : PairCore084 p) (m : ℤ) (r : ℝ)
    (hh0 : 0 < h) (hh1 : h < 1)
    (hA : ∀ (φ : ℝ) (j : Fin 24),
      HasDerivAt (H076 (fun z => sliceCoefficient p.2 z (slot070 j)) r φ)
        (Vm086 m φ (du086 p r h) (dv086 p r h) j) h)
    (hB : ∀ (φ : ℝ) (j : Fin 24),
      HasDerivAt (P076 (fun z => sliceCoefficient p.2 z (slot070 j)) r h)
        (J065 (Vm086 m φ (uMer085 p r h) (vMer085 p r h)) j
          + (m : ℝ) * Um086 m φ (uMer085 p r h) (vMer085 p r h) j) φ) :
    tangentialTerm (angularOutput p.2 r (omega075 hh0 hh1))
      = formAct (K 0) ((-h * s075 h) • lift073 (dv086 p r h))
        + formAct (K 1) ((s075 h)⁻¹ • lift073
            (fun j => J065 (vMer085 p r h) j + (m : ℝ) * uMer085 p r h j))
        + formAct (K 2) ((s075 h ^ 2) • lift073 (dv086 p r h)) := by
  have hT := KWLaneC077.tangential_w077 p.2 r hh0 hh1 0
    (fun j => KWActualMeridian075.smooth_coeff075 p.2 hp.2 j)
    (dv086 p r h)
    (fun j => J065 (vMer085 p r h) j + (m : ℝ) * uMer085 p r h j)
    (fun j => by
      have := (hA 0 j).deriv
      rwa [Vm086_zero] at this)
    (fun j => by
      have := (hB 0 j).deriv
      rwa [Um086_zero, Vm086_zero] at this)
  simpa [w076_at_zero hh0 hh1] using hT

end Omega

/-! ## 2. The two winding-`m` ACTUAL tangential rotation laws -/

section Cov

variable {h : ℝ}

/-- **Winding-`m` tangential rotation law, first field.** -/
theorem T_cov086_R (p : Pair084) (hp : PairCore084 p) (m : ℤ) (r : ℝ)
    (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ)
    (hAR : ∀ (φ : ℝ) (j : Fin 24),
      HasDerivAt (H076 (fun z => sliceCoefficient p.1 z (slot070 j)) r φ)
        (Um086 m φ (du086 p r h) (dv086 p r h) j) h)
    (hBR : ∀ (φ : ℝ) (j : Fin 24),
      HasDerivAt (P076 (fun z => sliceCoefficient p.1 z (slot070 j)) r h)
        (J065 (Um086 m φ (uMer085 p r h) (vMer085 p r h)) j
          - (m : ℝ) * Vm086 m φ (uMer085 p r h) (vMer085 p r h) j) φ)
    (hAI : ∀ (φ : ℝ) (j : Fin 24),
      HasDerivAt (H076 (fun z => sliceCoefficient p.2 z (slot070 j)) r φ)
        (Vm086 m φ (du086 p r h) (dv086 p r h) j) h)
    (hBI : ∀ (φ : ℝ) (j : Fin 24),
      HasDerivAt (P076 (fun z => sliceCoefficient p.2 z (slot070 j)) r h)
        (J065 (Vm086 m φ (uMer085 p r h) (vMer085 p r h)) j
          + (m : ℝ) * Um086 m φ (uMer085 p r h) (vMer085 p r h) j) φ)
    (hlift : UH076 φ (Real.cos ((m : ℝ) * φ)
            • lift073 (fun j => J065 (uMer085 p r h) j - (m : ℝ) * vMer085 p r h j)
          + (-Real.sin ((m : ℝ) * φ))
            • lift073 (fun j => J065 (vMer085 p r h) j + (m : ℝ) * uMer085 p r h j))
        = lift073 (fun j => J065 (Um086 m φ (uMer085 p r h) (vMer085 p r h)) j
            - (m : ℝ) * Vm086 m φ (uMer085 p r h) (vMer085 p r h) j)) :
    tangentialTerm (angularOutput p.1 r (w076 hh0 hh1 φ))
      = UH076 φ (Real.cos ((m : ℝ) * φ)
            • tangentialTerm (angularOutput p.1 r (omega075 hh0 hh1))
          + (-Real.sin ((m : ℝ) * φ))
            • tangentialTerm (angularOutput p.2 r (omega075 hh0 hh1))) := by
  have hT := KWLaneC077.tangential_w077 p.1 r hh0 hh1 φ
    (fun j => KWActualMeridian075.smooth_coeff075 p.1 hp.1 j)
    (Um086 m φ (du086 p r h) (dv086 p r h))
    (fun j => J065 (Um086 m φ (uMer085 p r h) (vMer085 p r h)) j
      - (m : ℝ) * Vm086 m φ (uMer085 p r h) (vMer085 p r h) j)
    (fun j => (hAR φ j).deriv) (fun j => (hBR φ j).deriv)
  rw [hT, lift_Um086, ← hlift, KWLaneC077.frame_assemble077,
    T_omega086_R p hp m r hh0 hh1 hAR hBR, T_omega086_I p hp m r hh0 hh1 hAI hBI,
    KWLaneC077.pair_assemble077]

/-- **Winding-`m` tangential rotation law, second field.** -/
theorem T_cov086_I (p : Pair084) (hp : PairCore084 p) (m : ℤ) (r : ℝ)
    (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ)
    (hAR : ∀ (φ : ℝ) (j : Fin 24),
      HasDerivAt (H076 (fun z => sliceCoefficient p.1 z (slot070 j)) r φ)
        (Um086 m φ (du086 p r h) (dv086 p r h) j) h)
    (hBR : ∀ (φ : ℝ) (j : Fin 24),
      HasDerivAt (P076 (fun z => sliceCoefficient p.1 z (slot070 j)) r h)
        (J065 (Um086 m φ (uMer085 p r h) (vMer085 p r h)) j
          - (m : ℝ) * Vm086 m φ (uMer085 p r h) (vMer085 p r h) j) φ)
    (hAI : ∀ (φ : ℝ) (j : Fin 24),
      HasDerivAt (H076 (fun z => sliceCoefficient p.2 z (slot070 j)) r φ)
        (Vm086 m φ (du086 p r h) (dv086 p r h) j) h)
    (hBI : ∀ (φ : ℝ) (j : Fin 24),
      HasDerivAt (P076 (fun z => sliceCoefficient p.2 z (slot070 j)) r h)
        (J065 (Vm086 m φ (uMer085 p r h) (vMer085 p r h)) j
          + (m : ℝ) * Um086 m φ (uMer085 p r h) (vMer085 p r h) j) φ)
    (hlift : UH076 φ (Real.sin ((m : ℝ) * φ)
            • lift073 (fun j => J065 (uMer085 p r h) j - (m : ℝ) * vMer085 p r h j)
          + Real.cos ((m : ℝ) * φ)
            • lift073 (fun j => J065 (vMer085 p r h) j + (m : ℝ) * uMer085 p r h j))
        = lift073 (fun j => J065 (Vm086 m φ (uMer085 p r h) (vMer085 p r h)) j
            + (m : ℝ) * Um086 m φ (uMer085 p r h) (vMer085 p r h) j)) :
    tangentialTerm (angularOutput p.2 r (w076 hh0 hh1 φ))
      = UH076 φ (Real.sin ((m : ℝ) * φ)
            • tangentialTerm (angularOutput p.1 r (omega075 hh0 hh1))
          + Real.cos ((m : ℝ) * φ)
            • tangentialTerm (angularOutput p.2 r (omega075 hh0 hh1))) := by
  have hT := KWLaneC077.tangential_w077 p.2 r hh0 hh1 φ
    (fun j => KWActualMeridian075.smooth_coeff075 p.2 hp.2 j)
    (Vm086 m φ (du086 p r h) (dv086 p r h))
    (fun j => J065 (Vm086 m φ (uMer085 p r h) (vMer085 p r h)) j
      + (m : ℝ) * Um086 m φ (uMer085 p r h) (vMer085 p r h) j)
    (fun j => (hAI φ j).deriv) (fun j => (hBI φ j).deriv)
  rw [hT, lift_Vm086, ← hlift, KWLaneC077.frame_assemble077,
    T_omega086_R p hp m r hh0 hh1 hAR hBR, T_omega086_I p hp m r hh0 hh1 hAI hBI,
    KWLaneC077.pair_assemble077]

end Cov

end KWTanJoin086

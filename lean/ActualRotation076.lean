/-
Packet 076 parent assembly, stated CONDITIONALLY on the lane-b covariance facts.

This module contains no derivative computation and no coefficient-table computation of
its own.  It is the exact step that lane a's Hilbert invariance makes available: given
that the two actual physical vectors and the two actual values at the ROTATED point are
the `UH076 φ` image of the phase-mixed accepted meridian data, the SUM of the two real
densities is unchanged.  The phase cancels only in the sum; neither field's density is
separately invariant, and nothing below asserts that it is.

The hypotheses `hWR`, `hWI`, `hvR`, `hvI`, `hgam` are exactly what the missing lane-b
covariance relations supply.  They are OPEN hypotheses here; this module therefore does
NOT deliver the frozen primary target, and says so.
-/
import HeightDerivative076
import HilbertRotation076
import CoefficientRotation076

set_option autoImplicit false

noncomputable section

namespace KWActualRot076

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWPole066 KWGlobal067
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

open KWDeriv075 KWRot076 KWModeRot076

/-- **The conditional every-longitude density identity.**  The `cos²+sin²` cross terms
cancel in the SUM of the two real densities, using only lane a's actual-Hilbert
invariance of `UH076` and the linearity of the literal `gammaFiber`. -/
theorem conditional_rotated_density076
    (vR vI : SliceCorrection) (r : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ)
    (A B LU LV : ValueVec)
    (hWR : W075 vR r (w076 hh0 hh1 φ)
        = UH076 φ (Real.cos φ • A + (-Real.sin φ) • B))
    (hWI : W075 vI r (w076 hh0 hh1 φ)
        = UH076 φ (Real.sin φ • A + Real.cos φ • B))
    (hvR : valueOutput vR r (w076 hh0 hh1 φ)
        = UH076 φ (Real.cos φ • LU + (-Real.sin φ) • LV))
    (hvI : valueOutput vI r (w076 hh0 hh1 φ)
        = UH076 φ (Real.sin φ • LU + Real.cos φ • LV))
    (hgam : ∀ x : ValueVec, gammaFiber (nrot076 h φ) (UH076 φ x)
        = UH076 φ (gammaFiber (n073 h (s075 h)) x)) :
    E075 vR r (w076 hh0 hh1 φ) + E075 vI r (w076 hh0 hh1 φ)
      = ‖A‖ ^ 2 + ‖B‖ ^ 2
        + (@inner ℝ _ _ (gammaFiber (n073 h (s075 h)) A) LU)
        + (@inner ℝ _ _ (gammaFiber (n073 h (s075 h)) B) LV) := by
  have hpy : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hns : ∀ x : ValueVec, ‖x‖ ^ 2 = (@inner ℝ _ _ x x) :=
    fun x => (real_inner_self_eq_norm_sq x).symm
  simp only [E075, hWR, hWI, hvR, hvI, w076_coe]
  rw [KWLaneA076.UH076_norm_sq, KWLaneA076.UH076_norm_sq, hgam, hgam,
    KWLaneA076.UH076_inner, KWLaneA076.UH076_inner]
  simp only [hns, KWAngularOperator.gammaFiber_add, KWAngularOperator.gammaFiber_smul,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  linear_combination
    ((@inner ℝ _ _ A A) + (@inner ℝ _ _ B B)
      + (@inner ℝ _ _ (gammaFiber (n073 h (s075 h)) A) LU)
      + (@inner ℝ _ _ (gammaFiber (n073 h (s075 h)) B) LV)) * hpy

/-- The same statement with the accepted 073 meridian data substituted: the right-hand
side is literally `KWInterface073.meridian073`, hence literally
`KWGlobal067.density067` by the accepted `KWMeridian074.meridian_density074`. -/
theorem conditional_rotated_density076_meridian
    (vR vI : SliceCorrection) (r : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ)
    (u v ud vd : Fin 24 → ℝ)
    (hWR : W075 vR r (w076 hh0 hh1 φ)
        = UH076 φ (Real.cos φ • WR073 h (s075 h) u v ud
            + (-Real.sin φ) • WI073 h (s075 h) u v vd))
    (hWI : W075 vI r (w076 hh0 hh1 φ)
        = UH076 φ (Real.sin φ • WR073 h (s075 h) u v ud
            + Real.cos φ • WI073 h (s075 h) u v vd))
    (hvR : valueOutput vR r (w076 hh0 hh1 φ)
        = UH076 φ (Real.cos φ • lift073 u + (-Real.sin φ) • lift073 v))
    (hvI : valueOutput vI r (w076 hh0 hh1 φ)
        = UH076 φ (Real.sin φ • lift073 u + Real.cos φ • lift073 v))
    (hgam : ∀ x : ValueVec, gammaFiber (nrot076 h φ) (UH076 φ x)
        = UH076 φ (gammaFiber (n073 h (s075 h)) x)) :
    E075 vR r (w076 hh0 hh1 φ) + E075 vI r (w076 hh0 hh1 φ)
      = meridian073 h (s075 h) u v ud vd := by
  rw [conditional_rotated_density076 vR vI r hh0 hh1 φ _ _ _ _ hWR hWI hvR hvI hgam]
  simp only [meridian073]

/-! ## The two VALUE hypotheses are discharged unconditionally -/

theorem UH076_pair_uPhi076 (φ : ℝ) (u v : Fin 24 → ℝ) :
    UH076 φ (Real.cos φ • lift073 u + (-Real.sin φ) • lift073 v) = lift073 (uPhi076 φ u v) := by
  rw [KWLaneA076.UH076_add, KWLaneA076.UH076_smul, KWLaneA076.UH076_smul,
    UH076_lift073, UH076_lift073, ← lift073_smul, ← lift073_smul, ← lift073_add]
  exact lift073_ext (fun j => by simp only [uPhi076]; try ring)

theorem UH076_pair_vPhi076 (φ : ℝ) (u v : Fin 24 → ℝ) :
    UH076 φ (Real.sin φ • lift073 u + Real.cos φ • lift073 v) = lift073 (vPhi076 φ u v) := by
  rw [KWLaneA076.UH076_add, KWLaneA076.UH076_smul, KWLaneA076.UH076_smul,
    UH076_lift073, UH076_lift073, ← lift073_smul, ← lift073_smul, ← lift073_add]
  exact lift073_ext (fun j => by simp only [vPhi076]; try ring)

/-- **The strongest unconditional-value form.**  The two VALUE hypotheses of
`conditional_rotated_density076_meridian` are discharged from the disclosed mode law;
only the two `W` rotation laws and the `gammaFiber` covariance remain open, and those
are exactly the missing lane-b facts. -/
theorem conditional_rotated_density076_modeValues
    (vR vI : SliceCorrection) (r : ℝ) (hm : ModeOneTrace070 vR vI r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (ud vd : Fin 24 → ℝ)
    (hWR : W075 vR r (w076 hh0 hh1 φ)
        = UH076 φ (Real.cos φ • WR073 h (s075 h)
              (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h) ud
            + (-Real.sin φ) • WI073 h (s075 h)
              (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h) vd))
    (hWI : W075 vI r (w076 hh0 hh1 φ)
        = UH076 φ (Real.sin φ • WR073 h (s075 h)
              (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h) ud
            + Real.cos φ • WI073 h (s075 h)
              (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h) vd))
    (hgam : ∀ x : ValueVec, gammaFiber (nrot076 h φ) (UH076 φ x)
        = UH076 φ (gammaFiber (n073 h (s075 h)) x)) :
    E075 vR r (w076 hh0 hh1 φ) + E075 vI r (w076 hh0 hh1 φ)
      = meridian073 h (s075 h) (u067 (traceProfile070 vR vI r) h)
          (v067 (traceProfile070 vR vI r) h) ud vd := by
  refine conditional_rotated_density076_meridian vR vI r hh0 hh1 φ _ _ ud vd hWR hWI ?_ ?_ hgam
  · rw [UH076_pair_uPhi076]
    exact rotated_value076_R vR vI r hm hh0 hh1 φ
  · rw [UH076_pair_vPhi076]
    exact rotated_value076_I vR vI r hm hh0 hh1 φ

/-- **The strongest form available in this packet.**  Lane b's compiled
`gamma_cov076` discharges the `gammaFiber` covariance, so the ONLY remaining open
hypotheses are the two `W` rotation laws -- which need the still-missing `M` and
`R042` covariances.  This is a conditional accepted partial, NOT the frozen target. -/
theorem conditional_rotated_density076_final
    (vR vI : SliceCorrection) (r : ℝ) (hm : ModeOneTrace070 vR vI r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (ud vd : Fin 24 → ℝ)
    (hWR : W075 vR r (w076 hh0 hh1 φ)
        = UH076 φ (Real.cos φ • WR073 h (s075 h)
              (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h) ud
            + (-Real.sin φ) • WI073 h (s075 h)
              (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h) vd))
    (hWI : W075 vI r (w076 hh0 hh1 φ)
        = UH076 φ (Real.sin φ • WR073 h (s075 h)
              (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h) ud
            + Real.cos φ • WI073 h (s075 h)
              (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h) vd)) :
    E075 vR r (w076 hh0 hh1 φ) + E075 vI r (w076 hh0 hh1 φ)
      = meridian073 h (s075 h) (u067 (traceProfile070 vR vI r) h)
          (v067 (traceProfile070 vR vI r) h) ud vd :=
  conditional_rotated_density076_modeValues vR vI r hm hh0 hh1 φ ud vd hWR hWI
    (fun x => KWLaneB076.gamma_cov076 h φ x)

end KWActualRot076

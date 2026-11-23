/-
Packet 075, helper lane c: the AZIMUTHAL chain rule at the actual sphere point,
and the ACTUAL value lift.

Nothing here assumes a derivative match, a coefficient map, a density equality,
integrability or positivity.  `azimuth_angularDeriv075` is a statement about an
arbitrary smooth ambient scalar; `actual_value075` is a statement about an
arbitrary `SliceCorrection`.
-/
import DerivativeInterface075

set_option autoImplicit false

noncomputable section

namespace KWLaneC075

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The azimuthal curve in explicit trigonometric form -/

/-- At the meridian point `(s,0,h)` the rotated point is literally
`(s cos φ, s sin φ, h)`, i.e. an affine combination of `cos φ` and `sin φ`. -/
theorem az_decomp075 (r h φ : ℝ) :
    (fun i => r * rot070 φ (meridian070 h) i : SpatialPoint)
      = Real.cos φ • (![r * KWDeriv075.s075 h, 0, 0] : SpatialPoint)
        + Real.sin φ • (![0, r * KWDeriv075.s075 h, 0] : SpatialPoint)
        + (![0, 0, r * h] : SpatialPoint) := by
  funext i
  fin_cases i <;>
    simp [rot070, meridian070, KWDeriv075.s075_eq_sCurve061] <;> ring

/-- The azimuthal curve at `φ = 0` is the polar point of `omega075`. -/
theorem az_base075 {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (r : ℝ) :
    (fun i => r * rot070 (0 : ℝ) (meridian070 h) i : SpatialPoint)
      = KWPhysPolar.polarR r (KWDeriv075.omega075 hh0 hh1) := by
  rw [KWDeriv075.polarR_omega075]
  funext i
  fin_cases i <;> simp [rot070, meridian070]

/-- The velocity of the azimuthal curve at `φ = 0` is `(0, r·s, 0)`: the radius
enters exactly once, and the height component is constant. -/
theorem az_hasDerivAt075 (r h : ℝ) :
    HasDerivAt (fun φ : ℝ => (fun i => r * rot070 φ (meridian070 h) i : SpatialPoint))
      (![0, r * KWDeriv075.s075 h, 0] : SpatialPoint) 0 := by
  have hA : HasDerivAt
      (fun φ : ℝ => Real.cos φ • (![r * KWDeriv075.s075 h, 0, 0] : SpatialPoint))
      ((-Real.sin 0) • (![r * KWDeriv075.s075 h, 0, 0] : SpatialPoint)) 0 :=
    (Real.hasDerivAt_cos 0).smul_const _
  have hB : HasDerivAt
      (fun φ : ℝ => Real.sin φ • (![0, r * KWDeriv075.s075 h, 0] : SpatialPoint))
      ((Real.cos 0) • (![0, r * KWDeriv075.s075 h, 0] : SpatialPoint)) 0 :=
    (Real.hasDerivAt_sin 0).smul_const _
  have hsum := (hA.add hB).add_const (![0, 0, r * h] : SpatialPoint)
  have hval : ((-Real.sin 0) • (![r * KWDeriv075.s075 h, 0, 0] : SpatialPoint)
      + (Real.cos 0) • (![0, r * KWDeriv075.s075 h, 0] : SpatialPoint))
      = (![0, r * KWDeriv075.s075 h, 0] : SpatialPoint) := by
    simp
  rw [hval] at hsum
  have hfun : (fun φ : ℝ => Real.cos φ • (![r * KWDeriv075.s075 h, 0, 0] : SpatialPoint)
      + Real.sin φ • (![0, r * KWDeriv075.s075 h, 0] : SpatialPoint)
      + (![0, 0, r * h] : SpatialPoint))
      = (fun φ : ℝ => (fun i => r * rot070 φ (meridian070 h) i : SpatialPoint)) := by
    funext φ
    exact (az_decomp075 r h φ).symm
  rw [hfun] at hsum
  exact hsum

/-! ## 2. The azimuthal chain rule -/

/-- **Lane c, target 1.**  The `j = 1` angular derivative at the actual sphere point
is the azimuthal scalar derivative divided by the meridian half-width `s = √(1-h²)`.
The radius cancels exactly. -/
theorem azimuth_angularDeriv075 {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (r : ℝ) :
    KWPhysDeriv.angularDeriv f (KWDeriv075.omega075 hh0 hh1) r 1
      = (KWDeriv075.s075 h)⁻¹ * deriv (KWDeriv075.G075 f r h) 0 := by
  have hsne : KWDeriv075.s075 h ≠ 0 := ne_of_gt (KWDeriv075.s075_pos hh0 hh1)
  have hbase := az_base075 hh0 hh1 r
  -- the left side: the projection term dies because the sphere point has `u 1 = 0`
  have hL : KWPhysDeriv.angularDeriv f (KWDeriv075.omega075 hh0 hh1) r 1
      = r * spatialCoordDeriv f (KWPhysPolar.polarR r (KWDeriv075.omega075 hh0 hh1)) 1 := by
    rw [KWPhysDeriv.angularDeriv_eq hf, KWDeriv075.omega075_one]
    ring
  -- the right side: chain rule along the azimuthal curve
  have hcomp : HasDerivAt (fun φ : ℝ => f (fun i => r * rot070 φ (meridian070 h) i))
      (fderiv ℝ f (fun i => r * rot070 (0 : ℝ) (meridian070 h) i)
        (![0, r * KWDeriv075.s075 h, 0] : SpatialPoint)) 0 :=
    ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0 (az_hasDerivAt075 r h)
  have hR : deriv (KWDeriv075.G075 f r h) 0
      = r * KWDeriv075.s075 h
        * spatialCoordDeriv f (KWPhysPolar.polarR r (KWDeriv075.omega075 hh0 hh1)) 1 := by
    show deriv (fun φ : ℝ => f (fun i => r * rot070 φ (meridian070 h) i)) 0 = _
    rw [hcomp.deriv, hbase, KWPhysDeriv.fderiv_eq_sum hf]
    simp [Fin.sum_univ_three]
  rw [hL, hR, mul_comm r (KWDeriv075.s075 h), mul_assoc, inv_mul_cancel_left₀ hsne]

/-! ## 3. The actual value lift -/

/-- **Lane c, target 2.**  The actual `ValueVec` output at the actual sphere point is
the 073 lift of the 24 slot coefficients evaluated at the scaled meridian point. -/
theorem actual_value075 (v : KWA3StaticSlices.SliceCorrection) (r : ℝ) {h : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) :
    KWValueCarrier.valueOutput v r (KWDeriv075.omega075 hh0 hh1)
      = KWInterface073.lift073 (fun j : Fin 24 =>
          KWCSliceJets.sliceCoefficient v (fun i => r * KWActual070.meridian070 h i)
            (KWActual070.slot070 j)) := by
  symm
  rw [KWInterface073.lift073_eq_iff]
  intro j
  rw [KWValueCarrier.valueOutput_apply, KWDeriv075.polarR_omega075]

end KWLaneC075

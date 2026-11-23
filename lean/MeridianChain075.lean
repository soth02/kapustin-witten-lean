/-
Packet 075, helper lane a: **the meridian chain rule**.

For a generic smooth ambient scalar `f : SpatialPoint → ℝ` the two in-plane slots of
the angular derivative at the actual sphere point `omega075 = (s, 0, h)` are exact
multiples of the ordinary one-variable derivative of the meridian trace `F075 f r`.

Nothing here assumes anything about `sliceCoefficient`; the parent instantiates.
-/
import DerivativeInterface075

set_option autoImplicit false

noncomputable section

namespace KWLaneA075

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

open KWDeriv075

/-! ## 1. The meridian tangent vector -/

/-- `d/dt (√(1-t²), 0, t)` evaluated at `t = h`. -/
noncomputable def dMer075 (h : ℝ) : SpatialPoint := ![-h / s075 h, 0, 1]

@[simp] theorem dMer075_zero (h : ℝ) : dMer075 h 0 = -h / s075 h := rfl
@[simp] theorem dMer075_one (h : ℝ) : dMer075 h 1 = 0 := rfl
@[simp] theorem dMer075_two (h : ℝ) : dMer075 h 2 = 1 := rfl

/-- The scaled meridian curve `t ↦ r · (√(1-t²), 0, t)` is differentiable with the
explicit tangent `r · dMer075 h`. -/
theorem meridian_hasDerivAt {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (r : ℝ) :
    HasDerivAt (fun t : ℝ => (fun i => r * meridian070 t i : SpatialPoint))
      (fun i => r * dMer075 h i) h := by
  have hs : s075 h ≠ 0 := ne_of_gt (s075_pos hh0 hh1)
  have hne : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hbase : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * h)) h := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * h) h := by
      simpa using hasDerivAt_pow 2 h
    simpa using hp.const_sub (1 : ℝ)
  have hcoef : -(2 * h) / (2 * Real.sqrt (1 - h ^ 2)) = -h / s075 h := by
    have : Real.sqrt (1 - h ^ 2) = s075 h := rfl
    rw [this]; field_simp; ring
  have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-h / s075 h) h := by
    have hh := hbase.sqrt hne
    rwa [hcoef] at hh
  have h0 : HasDerivAt (fun t : ℝ => r * meridian070 t 0) (r * dMer075 h 0) h :=
    hsq.const_mul r
  have h1 : HasDerivAt (fun t : ℝ => r * meridian070 t 1) (r * dMer075 h 1) h :=
    (hasDerivAt_const h (0 : ℝ)).const_mul r
  have h2 : HasDerivAt (fun t : ℝ => r * meridian070 t 2) (r * dMer075 h 2) h := by
    have hid : HasDerivAt (fun t : ℝ => t) 1 h := hasDerivAt_id h
    exact hid.const_mul r
  refine hasDerivAt_pi.mpr (fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ## 2. The meridian trace derivative in coordinates -/

/-- `deriv (F075 f r) h = r · ( (-h/s)·∂₀f + ∂₂f )` at the actual polar point. -/
theorem deriv_F075_eq {f : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (r : ℝ) :
    deriv (KWDeriv075.F075 f r) h
      = r * ((-h / s075 h)
              * spatialCoordDeriv f (KWPhysPolar.polarR r (omega075 hh0 hh1)) 0
            + spatialCoordDeriv f (KWPhysPolar.polarR r (omega075 hh0 hh1)) 2) := by
  have hcurve := meridian_hasDerivAt hh0 hh1 r
  have hcomp : HasDerivAt (KWDeriv075.F075 f r)
      (fderiv ℝ f (fun i => r * meridian070 h i) (fun i => r * dMer075 h i)) h :=
    ((hf.differentiable (by simp) (fun i => r * meridian070 h i)).hasFDerivAt).comp_hasDerivAt
      h hcurve
  rw [hcomp.deriv, KWPhysDeriv.fderiv_eq_sum hf, ← polarR_omega075 hh0 hh1 r,
    Fin.sum_univ_three]
  simp only [dMer075_zero, dMer075_one, dMer075_two]
  ring

/-! ## 3. The angular derivative in coordinates at the actual point -/

/-- `angularDeriv` at `omega075` expanded through the literal coordinates `(s,0,h)`. -/
theorem angularDeriv_omega075_eq {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (r : ℝ) (j : Fin 3) :
    KWPhysDeriv.angularDeriv f (omega075 hh0 hh1) r j
      = r * (spatialCoordDeriv f (KWPhysPolar.polarR r (omega075 hh0 hh1)) j
          - ((omega075 hh0 hh1 : sphere (0 : E3) 1) : E3) j
            * (s075 h * spatialCoordDeriv f (KWPhysPolar.polarR r (omega075 hh0 hh1)) 0
              + h * spatialCoordDeriv f (KWPhysPolar.polarR r (omega075 hh0 hh1)) 2)) := by
  rw [KWPhysDeriv.angularDeriv_eq hf, Fin.sum_univ_three]
  simp only [omega075_zero, omega075_one, omega075_two]
  ring

/-! ## 4. The two meridian slots -/

theorem meridian_angularDeriv075_zero {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (r : ℝ) :
    KWPhysDeriv.angularDeriv f (KWDeriv075.omega075 hh0 hh1) r 0
      = (-h * KWDeriv075.s075 h) * deriv (KWDeriv075.F075 f r) h := by
  have hs : s075 h ≠ 0 := ne_of_gt (s075_pos hh0 hh1)
  have hs2 : (s075 h) ^ 2 = 1 - h ^ 2 := s075_sq hh1 hh0
  rw [angularDeriv_omega075_eq hf hh0 hh1 r 0, deriv_F075_eq hf hh0 hh1 r]
  simp only [omega075_zero]
  field_simp
  linear_combination (-(r * s075 h * spatialCoordDeriv f (KWPhysPolar.polarR r (omega075 hh0 hh1)) 0)) * hs2

theorem meridian_angularDeriv075_two {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (r : ℝ) :
    KWPhysDeriv.angularDeriv f (KWDeriv075.omega075 hh0 hh1) r 2
      = (KWDeriv075.s075 h) ^ 2 * deriv (KWDeriv075.F075 f r) h := by
  have hs : s075 h ≠ 0 := ne_of_gt (s075_pos hh0 hh1)
  have hs2 : (s075 h) ^ 2 = 1 - h ^ 2 := s075_sq hh1 hh0
  rw [angularDeriv_omega075_eq hf hh0 hh1 r 2, deriv_F075_eq hf hh0 hh1 r]
  simp only [omega075_two]
  field_simp
  linear_combination (-(r * s075 h * spatialCoordDeriv f (KWPhysPolar.polarR r (omega075 hh0 hh1)) 2)) * hs2

/-- **Lane a primary event.** -/
theorem meridian_angularDeriv075 {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (r : ℝ) :
    KWPhysDeriv.angularDeriv f (KWDeriv075.omega075 hh0 hh1) r 0
        = (-h * KWDeriv075.s075 h) * deriv (KWDeriv075.F075 f r) h
  ∧ KWPhysDeriv.angularDeriv f (KWDeriv075.omega075 hh0 hh1) r 2
        = (KWDeriv075.s075 h) ^ 2 * deriv (KWDeriv075.F075 f r) h :=
  ⟨meridian_angularDeriv075_zero hf hh0 hh1 r, meridian_angularDeriv075_two hf hh0 hh1 r⟩

end KWLaneA075

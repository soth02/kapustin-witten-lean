/-
Packet 076, helper lane c: **the rotated chart chain rule**.

For a generic smooth ambient scalar `f : SpatialPoint → ℝ` the three slots of the
angular derivative at the ACTUAL rotated sphere point `w076 hh0 hh1 φ = (s cos φ,
s sin φ, h)` are exact combinations of the two one-variable trace derivatives
`dh = deriv (H076 f r φ) h` (rotated meridian) and `dp = deriv (P076 f r h) φ`
(azimuth).  At `φ = 0` these collapse to the accepted 075 meridian/azimuth lanes.

Nothing here assumes anything about `sliceCoefficient`; the parent instantiates.
-/
import RotationInterface076

set_option autoImplicit false

noncomputable section

namespace KWLaneC076

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

open KWDeriv075
open KWRot076

/-! ## 1. The two rotated tangent vectors -/

/-- `d/dt (rot070 φ (meridian070 t))` at `t = h`, i.e. `(cos φ ·(-h/s), sin φ ·(-h/s), 1)`. -/
noncomputable def dH076 (h φ : ℝ) : SpatialPoint :=
  ![Real.cos φ * (-h / s075 h), Real.sin φ * (-h / s075 h), 1]

@[simp] theorem dH076_zero (h φ : ℝ) : dH076 h φ 0 = Real.cos φ * (-h / s075 h) := rfl
@[simp] theorem dH076_one (h φ : ℝ) : dH076 h φ 1 = Real.sin φ * (-h / s075 h) := rfl
@[simp] theorem dH076_two (h φ : ℝ) : dH076 h φ 2 = 1 := rfl

/-- `d/dθ (rot070 θ (meridian070 h))` at `θ = φ`, i.e. `(-sin φ · s, cos φ · s, 0)`. -/
noncomputable def dP076 (h φ : ℝ) : SpatialPoint :=
  ![-(Real.sin φ) * s075 h, Real.cos φ * s075 h, 0]

@[simp] theorem dP076_zero (h φ : ℝ) : dP076 h φ 0 = -(Real.sin φ) * s075 h := rfl
@[simp] theorem dP076_one (h φ : ℝ) : dP076 h φ 1 = Real.cos φ * s075 h := rfl
@[simp] theorem dP076_two (h φ : ℝ) : dP076 h φ 2 = 0 := rfl

/-! ## 2. The two rotated curves and their honest derivatives -/

/-- The rotated meridian curve is `s(t) • (r cos φ, r sin φ, 0) + t • (0,0,r)`. -/
theorem rotH_decomp076 (r φ t : ℝ) :
    (fun i => r * rot070 φ (meridian070 t) i : SpatialPoint)
      = s075 t • (![r * Real.cos φ, r * Real.sin φ, 0] : SpatialPoint)
        + t • (![0, 0, r] : SpatialPoint) := by
  funext i
  fin_cases i <;>
    simp [rot070, meridian070, KWDeriv075.s075_eq_sCurve061] <;> ring

theorem rotH_hasDerivAt076 {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (r φ : ℝ) :
    HasDerivAt (fun t : ℝ => (fun i => r * rot070 φ (meridian070 t) i : SpatialPoint))
      (fun i => r * dH076 h φ i) h := by
  have hs : s075 h ≠ 0 := ne_of_gt (s075_pos hh0 hh1)
  have hne : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hbase : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * h)) h := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * h) h := by
      simpa using hasDerivAt_pow 2 h
    simpa using hp.const_sub (1 : ℝ)
  have hcoef : -(2 * h) / (2 * Real.sqrt (1 - h ^ 2)) = -h / s075 h := by
    have hss : Real.sqrt (1 - h ^ 2) = s075 h := rfl
    rw [hss]; field_simp; ring
  have hsq : HasDerivAt (fun t : ℝ => s075 t) (-h / s075 h) h := by
    have hh := hbase.sqrt hne
    rwa [hcoef] at hh
  have hA := hsq.smul_const (![r * Real.cos φ, r * Real.sin φ, 0] : SpatialPoint)
  have hid : HasDerivAt (fun t : ℝ => t) 1 h := hasDerivAt_id h
  have hB := hid.smul_const (![0, 0, r] : SpatialPoint)
  have hsum := hA.add hB
  have hval : ((-h / s075 h) • (![r * Real.cos φ, r * Real.sin φ, 0] : SpatialPoint)
      + (1 : ℝ) • (![0, 0, r] : SpatialPoint))
      = (fun i => r * dH076 h φ i : SpatialPoint) := by
    funext i
    fin_cases i <;> simp [dH076] <;> ring
  rw [hval] at hsum
  have hfun : (fun t : ℝ => s075 t • (![r * Real.cos φ, r * Real.sin φ, 0] : SpatialPoint)
      + t • (![0, 0, r] : SpatialPoint))
      = (fun t : ℝ => (fun i => r * rot070 φ (meridian070 t) i : SpatialPoint)) := by
    funext t
    exact (rotH_decomp076 r φ t).symm
  rw [hfun] at hsum
  exact hsum

/-- The azimuthal curve through the rotated point, in explicit trigonometric form. -/
theorem rotP_decomp076 (r h θ : ℝ) :
    (fun i => r * rot070 θ (meridian070 h) i : SpatialPoint)
      = Real.cos θ • (![r * s075 h, 0, 0] : SpatialPoint)
        + Real.sin θ • (![0, r * s075 h, 0] : SpatialPoint)
        + (![0, 0, r * h] : SpatialPoint) := by
  funext i
  fin_cases i <;>
    simp [rot070, meridian070, KWDeriv075.s075_eq_sCurve061] <;> ring

theorem rotP_hasDerivAt076 (r h φ : ℝ) :
    HasDerivAt (fun θ : ℝ => (fun i => r * rot070 θ (meridian070 h) i : SpatialPoint))
      (fun i => r * dP076 h φ i) φ := by
  have hA : HasDerivAt
      (fun θ : ℝ => Real.cos θ • (![r * s075 h, 0, 0] : SpatialPoint))
      ((-Real.sin φ) • (![r * s075 h, 0, 0] : SpatialPoint)) φ :=
    (Real.hasDerivAt_cos φ).smul_const _
  have hB : HasDerivAt
      (fun θ : ℝ => Real.sin θ • (![0, r * s075 h, 0] : SpatialPoint))
      ((Real.cos φ) • (![0, r * s075 h, 0] : SpatialPoint)) φ :=
    (Real.hasDerivAt_sin φ).smul_const _
  have hsum := (hA.add hB).add_const (![0, 0, r * h] : SpatialPoint)
  have hval : ((-Real.sin φ) • (![r * s075 h, 0, 0] : SpatialPoint)
      + (Real.cos φ) • (![0, r * s075 h, 0] : SpatialPoint))
      = (fun i => r * dP076 h φ i : SpatialPoint) := by
    funext i
    fin_cases i <;> simp [dP076] <;> ring
  rw [hval] at hsum
  have hfun : (fun θ : ℝ => Real.cos θ • (![r * s075 h, 0, 0] : SpatialPoint)
      + Real.sin θ • (![0, r * s075 h, 0] : SpatialPoint)
      + (![0, 0, r * h] : SpatialPoint))
      = (fun θ : ℝ => (fun i => r * rot070 θ (meridian070 h) i : SpatialPoint)) := by
    funext θ
    exact (rotP_decomp076 r h θ).symm
  rw [hfun] at hsum
  exact hsum

/-! ## 3. The two trace derivatives in coordinates -/

theorem deriv_H076_eq {f : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (r φ : ℝ) :
    deriv (KWRot076.H076 f r φ) h
      = r * (Real.cos φ * (-h / s075 h)
              * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 0
            + Real.sin φ * (-h / s075 h)
              * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 1
            + spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 2) := by
  have hcurve := rotH_hasDerivAt076 hh0 hh1 r φ
  have hcomp : HasDerivAt (KWRot076.H076 f r φ)
      (fderiv ℝ f (fun i => r * rot070 φ (meridian070 h) i) (fun i => r * dH076 h φ i)) h :=
    ((hf.differentiable (by simp) (fun i => r * rot070 φ (meridian070 h) i)).hasFDerivAt).comp_hasDerivAt
      h hcurve
  rw [hcomp.deriv, KWPhysDeriv.fderiv_eq_sum hf, ← polarR_w076 hh0 hh1 φ r, Fin.sum_univ_three]
  simp only [dH076_zero, dH076_one, dH076_two]
  ring

theorem deriv_P076_eq {f : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (r φ : ℝ) :
    deriv (KWRot076.P076 f r h) φ
      = r * (-(Real.sin φ) * s075 h
              * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 0
            + Real.cos φ * s075 h
              * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 1) := by
  have hcurve := rotP_hasDerivAt076 r h φ
  have hcomp : HasDerivAt (KWRot076.P076 f r h)
      (fderiv ℝ f (fun i => r * rot070 φ (meridian070 h) i) (fun i => r * dP076 h φ i)) φ :=
    ((hf.differentiable (by simp) (fun i => r * rot070 φ (meridian070 h) i)).hasFDerivAt).comp_hasDerivAt
      φ hcurve
  rw [hcomp.deriv, KWPhysDeriv.fderiv_eq_sum hf, ← polarR_w076 hh0 hh1 φ r, Fin.sum_univ_three]
  simp only [dP076_zero, dP076_one, dP076_two]
  ring

/-! ## 4. The angular derivative at the rotated point -/

theorem angularDeriv_w076_eq {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (r φ : ℝ) (j : Fin 3) :
    KWPhysDeriv.angularDeriv f (w076 hh0 hh1 φ) r j
      = r * (spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) j
          - ((w076 hh0 hh1 φ : sphere (0 : E3) 1) : E3) j
            * (Real.cos φ * s075 h
                * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 0
              + Real.sin φ * s075 h
                * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 1
              + h * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 2)) := by
  rw [KWPhysDeriv.angularDeriv_eq hf, Fin.sum_univ_three]
  simp only [w076_zero, w076_one, w076_two]

/-! ## 5. The three rotated chart identities -/

theorem rotated_angularDeriv076_zero {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (r φ : ℝ) :
    KWPhysDeriv.angularDeriv f (w076 hh0 hh1 φ) r 0
      = -h * KWDeriv075.s075 h * Real.cos φ * deriv (KWRot076.H076 f r φ) h
        - Real.sin φ / KWDeriv075.s075 h * deriv (KWRot076.P076 f r h) φ := by
  have hs : s075 h ≠ 0 := ne_of_gt (s075_pos hh0 hh1)
  have hs2 : (s075 h) ^ 2 = 1 - h ^ 2 := s075_sq hh1 hh0
  have hpy : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hu : s075 h * (s075 h)⁻¹ = 1 := mul_inv_cancel₀ hs
  rw [angularDeriv_w076_eq hf hh0 hh1 r φ 0, deriv_H076_eq hf hh0 hh1 r φ,
    deriv_P076_eq hf hh0 hh1 r φ, w076_zero]
  linear_combination
      (-(r * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 0)) * hpy
    + (r * (-(Real.cos φ ^ 2) * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 0
        - Real.cos φ * Real.sin φ
          * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 1)) * hs2
    + (r * (-(h ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2)
          * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 0
        - Real.cos φ * Real.sin φ * (h ^ 2 - 1)
          * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 1)) * hu

theorem rotated_angularDeriv076_one {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (r φ : ℝ) :
    KWPhysDeriv.angularDeriv f (w076 hh0 hh1 φ) r 1
      = -h * KWDeriv075.s075 h * Real.sin φ * deriv (KWRot076.H076 f r φ) h
        + Real.cos φ / KWDeriv075.s075 h * deriv (KWRot076.P076 f r h) φ := by
  have hs : s075 h ≠ 0 := ne_of_gt (s075_pos hh0 hh1)
  have hs2 : (s075 h) ^ 2 = 1 - h ^ 2 := s075_sq hh1 hh0
  have hpy : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hu : s075 h * (s075 h)⁻¹ = 1 := mul_inv_cancel₀ hs
  rw [angularDeriv_w076_eq hf hh0 hh1 r φ 1, deriv_H076_eq hf hh0 hh1 r φ,
    deriv_P076_eq hf hh0 hh1 r φ, w076_one]
  linear_combination
      (-(r * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 1)) * hpy
    + (r * (-(Real.sin φ * Real.cos φ)
          * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 0
        - Real.sin φ ^ 2
          * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 1)) * hs2
    + (r * (-(Real.sin φ * Real.cos φ * (h ^ 2 - 1))
          * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 0
        - (h ^ 2 * Real.sin φ ^ 2 + Real.cos φ ^ 2)
          * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 1)) * hu

theorem rotated_angularDeriv076_two {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (r φ : ℝ) :
    KWPhysDeriv.angularDeriv f (w076 hh0 hh1 φ) r 2
      = (KWDeriv075.s075 h) ^ 2 * deriv (KWRot076.H076 f r φ) h := by
  have hs : s075 h ≠ 0 := ne_of_gt (s075_pos hh0 hh1)
  have hs2 : (s075 h) ^ 2 = 1 - h ^ 2 := s075_sq hh1 hh0
  have hu : s075 h * (s075 h)⁻¹ = 1 := mul_inv_cancel₀ hs
  rw [angularDeriv_w076_eq hf hh0 hh1 r φ 2, deriv_H076_eq hf hh0 hh1 r φ, w076_two]
  linear_combination
      (-(r * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 2)) * hs2
    + (r * (h * s075 h * Real.cos φ
          * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 0
        + h * s075 h * Real.sin φ
          * spatialCoordDeriv f (KWPhysPolar.polarR r (w076 hh0 hh1 φ)) 1)) * hu

/-- **Lane c primary event.**  The rotated chart chain rule, all three slots. -/
theorem rotated_angularDeriv076 {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (r φ : ℝ) :
    KWPhysDeriv.angularDeriv f (w076 hh0 hh1 φ) r 0
        = -h * KWDeriv075.s075 h * Real.cos φ * deriv (KWRot076.H076 f r φ) h
          - Real.sin φ / KWDeriv075.s075 h * deriv (KWRot076.P076 f r h) φ
  ∧ KWPhysDeriv.angularDeriv f (w076 hh0 hh1 φ) r 1
        = -h * KWDeriv075.s075 h * Real.sin φ * deriv (KWRot076.H076 f r φ) h
          + Real.cos φ / KWDeriv075.s075 h * deriv (KWRot076.P076 f r h) φ
  ∧ KWPhysDeriv.angularDeriv f (w076 hh0 hh1 φ) r 2
        = (KWDeriv075.s075 h) ^ 2 * deriv (KWRot076.H076 f r φ) h :=
  ⟨rotated_angularDeriv076_zero hf hh0 hh1 r φ,
   rotated_angularDeriv076_one hf hh0 hh1 r φ,
   rotated_angularDeriv076_two hf hh0 hh1 r φ⟩

/-! ## 6. Discriminating numeric control (PI-003/022)

At `φ = π/2`, `h = 3/5`, `s = 4/5`, `r = 2` the rotated point is `w = (0, 4/5, 3/5)`.

* For `f = fun z => z 0` the expected slots are `(2, 0, 0)` with `dh = 0`, `dp = -8/5`.
* For `f = fun z => z 1` the expected slots are `(0, 18/25, -24/25)`.

A dropped rotated derivative index cannot satisfy both rows: the `f = z 1` row
separates slot 1 (`18/25`) from slot 2 (`-24/25`) and from slot 0 (`0`), while the
`f = z 0` row pins slot 0 to `2`.
-/

theorem contDiff_proj076 (k : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => z k) :=
  contDiff_apply ℝ ℝ k

theorem coordDeriv_proj_self (z : SpatialPoint) (k : Fin 3) :
    spatialCoordDeriv (fun x : SpatialPoint => x k) z k = 1 := by
  have hfun : (fun t : ℝ => (Function.update z k t) k) = fun t : ℝ => t := by
    funext t; simp
  show deriv (fun t : ℝ => (Function.update z k t) k) (z k) = 1
  rw [hfun]
  simp

theorem coordDeriv_proj_ne (z : SpatialPoint) (k j : Fin 3) (hjk : j ≠ k) :
    spatialCoordDeriv (fun x : SpatialPoint => x k) z j = 0 := by
  have hfun : (fun t : ℝ => (Function.update z j t) k) = fun _ : ℝ => z k := by
    funext t; simp [Function.update_apply, Ne.symm hjk]
  show deriv (fun t : ℝ => (Function.update z j t) k) (z j) = 0
  rw [hfun]
  simp

theorem s075_three_fifths : s075 (3 / 5 : ℝ) = 4 / 5 := by
  show Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5
  rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- **Lane c discriminating control.** -/
theorem control_quarterturn076 (hh0 : (0 : ℝ) < 3 / 5) (hh1 : (3 / 5 : ℝ) < 1) :
    KWPhysDeriv.angularDeriv (fun z : SpatialPoint => z 0)
        (w076 hh0 hh1 (Real.pi / 2)) 2 0 = 2
  ∧ KWPhysDeriv.angularDeriv (fun z : SpatialPoint => z 0)
        (w076 hh0 hh1 (Real.pi / 2)) 2 1 = 0
  ∧ KWPhysDeriv.angularDeriv (fun z : SpatialPoint => z 0)
        (w076 hh0 hh1 (Real.pi / 2)) 2 2 = 0
  ∧ deriv (KWRot076.H076 (fun z : SpatialPoint => z 0) 2 (Real.pi / 2)) (3 / 5) = 0
  ∧ deriv (KWRot076.P076 (fun z : SpatialPoint => z 0) 2 (3 / 5)) (Real.pi / 2) = -(8 / 5)
  ∧ KWPhysDeriv.angularDeriv (fun z : SpatialPoint => z 1)
        (w076 hh0 hh1 (Real.pi / 2)) 2 0 = 0
  ∧ KWPhysDeriv.angularDeriv (fun z : SpatialPoint => z 1)
        (w076 hh0 hh1 (Real.pi / 2)) 2 1 = 18 / 25
  ∧ KWPhysDeriv.angularDeriv (fun z : SpatialPoint => z 1)
        (w076 hh0 hh1 (Real.pi / 2)) 2 2 = -(24 / 25) := by
  have hcos : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hsin : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hsv : s075 (3 / 5 : ℝ) = 4 / 5 := s075_three_fifths
  set PT : SpatialPoint := KWPhysPolar.polarR 2 (w076 hh0 hh1 (Real.pi / 2)) with hPT
  have hw0 : ((w076 hh0 hh1 (Real.pi / 2) : sphere (0 : E3) 1) : E3) 0 = 0 := by
    rw [w076_zero, hcos]; ring
  have hw1 : ((w076 hh0 hh1 (Real.pi / 2) : sphere (0 : E3) 1) : E3) 1 = 4 / 5 := by
    rw [w076_one, hsin, hsv]; ring
  have hw2 : ((w076 hh0 hh1 (Real.pi / 2) : sphere (0 : E3) 1) : E3) 2 = 3 / 5 :=
    w076_two hh0 hh1 (Real.pi / 2)
  -- f = fun z => z 0
  have hA0 : spatialCoordDeriv (fun x : SpatialPoint => x 0) PT 0 = 1 :=
    coordDeriv_proj_self PT 0
  have hA1 : spatialCoordDeriv (fun x : SpatialPoint => x 0) PT 1 = 0 :=
    coordDeriv_proj_ne PT 0 1 (by decide)
  have hA2 : spatialCoordDeriv (fun x : SpatialPoint => x 0) PT 2 = 0 :=
    coordDeriv_proj_ne PT 0 2 (by decide)
  -- f = fun z => z 1
  have hB0 : spatialCoordDeriv (fun x : SpatialPoint => x 1) PT 0 = 0 :=
    coordDeriv_proj_ne PT 1 0 (by decide)
  have hB1 : spatialCoordDeriv (fun x : SpatialPoint => x 1) PT 1 = 1 :=
    coordDeriv_proj_self PT 1
  have hB2 : spatialCoordDeriv (fun x : SpatialPoint => x 1) PT 2 = 0 :=
    coordDeriv_proj_ne PT 1 2 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [angularDeriv_w076_eq (contDiff_proj076 0) hh0 hh1 2 (Real.pi / 2) 0, ← hPT,
      hA0, hA1, hA2, hw0]
    ring
  · rw [angularDeriv_w076_eq (contDiff_proj076 0) hh0 hh1 2 (Real.pi / 2) 1, ← hPT,
      hA0, hA1, hA2, hw1, hcos, hsin, hsv]
    ring
  · rw [angularDeriv_w076_eq (contDiff_proj076 0) hh0 hh1 2 (Real.pi / 2) 2, ← hPT,
      hA0, hA1, hA2, hw2, hcos, hsin, hsv]
    ring
  · rw [deriv_H076_eq (contDiff_proj076 0) hh0 hh1 2 (Real.pi / 2), ← hPT,
      hA0, hA1, hA2, hcos, hsin, hsv]
    ring
  · rw [deriv_P076_eq (contDiff_proj076 0) hh0 hh1 2 (Real.pi / 2), ← hPT,
      hA0, hA1, hcos, hsin, hsv]
    ring
  · rw [angularDeriv_w076_eq (contDiff_proj076 1) hh0 hh1 2 (Real.pi / 2) 0, ← hPT,
      hB0, hB1, hB2, hw0]
    ring
  · rw [angularDeriv_w076_eq (contDiff_proj076 1) hh0 hh1 2 (Real.pi / 2) 1, ← hPT,
      hB0, hB1, hB2, hw1, hcos, hsin, hsv]
    ring
  · rw [angularDeriv_w076_eq (contDiff_proj076 1) hh0 hh1 2 (Real.pi / 2) 2, ← hPT,
      hB0, hB1, hB2, hw2, hcos, hsin, hsv]
    ring

end KWLaneC076

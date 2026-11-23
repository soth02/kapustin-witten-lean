/-
Packet 076 shared interface: the ACTUAL rotated sphere point, the rotated scalar
trace curves and the literal frame rotation on the actual `ValueVec` carrier.

Nothing here assumes a covariance law, an isometry, a derivative transport, a
density equality, integrability or positivity.  `w076` is the honest sphere
subtype element whose underlying `E3` vector is literally the coordinate tuple
`rot070 φ (meridian070 h)`, and `UH076` is FIXED by the accepted slot bijection
and the accepted literal `KWPole065.U065` formula; it is not a freely supplied
isometry.
-/
import ActualMeridian075

set_option autoImplicit false

noncomputable section

namespace KWRot076

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

open KWDeriv075

/-! ## 1. The actual rotated sphere point -/

/-- The literal rotated unit vector `(s cos φ, s sin φ, h)` as an `E3` element. -/
noncomputable def nrot076 (h φ : ℝ) : E3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (rot070 φ (meridian070 h))

@[simp] theorem nrot076_zero (h φ : ℝ) : nrot076 h φ 0 = Real.cos φ * s075 h := by
  show Real.cos φ * KWCompact061.sCurve061 h - Real.sin φ * 0 = Real.cos φ * s075 h
  rw [← s075_eq_sCurve061]; ring

@[simp] theorem nrot076_one (h φ : ℝ) : nrot076 h φ 1 = Real.sin φ * s075 h := by
  show Real.sin φ * KWCompact061.sCurve061 h + Real.cos φ * 0 = Real.sin φ * s075 h
  rw [← s075_eq_sCurve061]; ring

@[simp] theorem nrot076_two (h φ : ℝ) : nrot076 h φ 2 = h := rfl

theorem nrot076_norm_eq_one {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    ‖nrot076 h φ‖ = 1 := by
  have hs2 : (s075 h) ^ 2 = 1 - h ^ 2 := s075_sq hh1 hh0
  have hpy : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖nrot076 h φ i‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_three, nrot076_zero, nrot076_one, nrot076_two,
      Real.norm_eq_abs, sq_abs]
    nlinarith [hs2, hpy]
  rw [hsum, Real.sqrt_one]

/-- **The actual rotated sphere point of the plan.** -/
noncomputable def w076 {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) : sphere (0 : E3) 1 :=
  ⟨nrot076 h φ, by simpa [mem_sphere_zero_iff_norm] using nrot076_norm_eq_one hh0 hh1 φ⟩

@[simp] theorem w076_coe {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    ((w076 hh0 hh1 φ : sphere (0 : E3) 1) : E3) = nrot076 h φ := rfl

@[simp] theorem w076_zero {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    ((w076 hh0 hh1 φ : sphere (0 : E3) 1) : E3) 0 = Real.cos φ * s075 h := nrot076_zero h φ
@[simp] theorem w076_one {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    ((w076 hh0 hh1 φ : sphere (0 : E3) 1) : E3) 1 = Real.sin φ * s075 h := nrot076_one h φ
@[simp] theorem w076_two {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    ((w076 hh0 hh1 φ : sphere (0 : E3) 1) : E3) 2 = h := rfl

/-- At `φ = 0` the rotated point is literally the accepted meridian point. -/
theorem w076_at_zero {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    w076 hh0 hh1 0 = omega075 hh0 hh1 := by
  refine Subtype.ext ?_
  funext i
  fin_cases i
  · show nrot076 h 0 0 = s075 h
    rw [nrot076_zero, Real.cos_zero]; ring
  · show nrot076 h 0 1 = 0
    rw [nrot076_one, Real.sin_zero]; ring
  · rfl

/-- The polar point of `w076` is literally the scaled rotated meridian point. -/
theorem polarR_w076 {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ r : ℝ) :
    KWPhysPolar.polarR r (w076 hh0 hh1 φ) = (fun i => r * rot070 φ (meridian070 h) i) := by
  funext i
  fin_cases i
  · show r * nrot076 h φ 0 = r * (Real.cos φ * KWCompact061.sCurve061 h - Real.sin φ * 0)
    rw [nrot076_zero, ← s075_eq_sCurve061]; ring
  · show r * nrot076 h φ 1 = r * (Real.sin φ * KWCompact061.sCurve061 h + Real.cos φ * 0)
    rw [nrot076_one, ← s075_eq_sCurve061]; ring
  · rfl

/-! ## 2. The two rotated scalar trace curves -/

/-- The rotated meridian ("height") trace of an ambient scalar at fixed radius and
longitude.  At `φ = 0` this is literally `F075`. -/
noncomputable def H076 (f : SpatialPoint → ℝ) (r φ : ℝ) : ℝ → ℝ :=
  fun t => f (fun i => r * rot070 φ (meridian070 t) i)

/-- The azimuthal trace at fixed radius and height: literally `G075`. -/
noncomputable def P076 (f : SpatialPoint → ℝ) (r h : ℝ) : ℝ → ℝ :=
  fun θ => f (fun i => r * rot070 θ (meridian070 h) i)

theorem P076_eq_G075 (f : SpatialPoint → ℝ) (r h : ℝ) : P076 f r h = G075 f r h := rfl

theorem H076_at_zero (f : SpatialPoint → ℝ) (r : ℝ) : H076 f r 0 = F075 f r := by
  funext t
  show f (fun i => r * rot070 0 (meridian070 t) i) = f (fun i => r * meridian070 t i)
  congr 1
  funext i
  fin_cases i <;> simp [rot070, meridian070]

/-! ## 3. The literal frame rotation on the actual `ValueVec` carrier -/

/-- `flat x j = x (slot070 j)`: the accepted slot bijection read backwards. -/
noncomputable def flat076 (x : ValueVec) : Fin 24 → ℝ := fun j => x (slot070 j)

@[simp] theorem flat076_lift073 (x : Fin 24 → ℝ) : flat076 (lift073 x) = x := by
  funext j; exact lift073_slot070 x j

@[simp] theorem lift073_flat076 (x : ValueVec) : lift073 (flat076 x) = x := by
  funext s
  show flat076 x (slotIdx070 s) = x s
  show x (slot070 (slotIdx070 s)) = x s
  rw [slot070_slotIdx070]

/-- **The frame rotation.**  It is *fixed* by the accepted `U065` and the accepted
slot bijection; no isometry or covariance property is assumed here. -/
noncomputable def UH076 (φ : ℝ) (x : ValueVec) : ValueVec := lift073 (U065 φ (flat076 x))

@[simp] theorem UH076_lift073 (φ : ℝ) (x : Fin 24 → ℝ) :
    UH076 φ (lift073 x) = lift073 (U065 φ x) := by
  simp only [UH076, flat076_lift073]

@[simp] theorem UH076_slot070 (φ : ℝ) (x : ValueVec) (j : Fin 24) :
    UH076 φ x (slot070 j) = U065 φ (flat076 x) j := lift073_slot070 _ j

theorem UH076_at_zero (x : ValueVec) : UH076 0 x = x := by
  have : U065 0 (flat076 x) = flat076 x := by
    funext j; simp [U065]
  rw [UH076, this, lift073_flat076]

end KWRot076

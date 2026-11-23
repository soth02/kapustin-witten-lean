/-
Packet 075 parent interface: the ACTUAL sphere point, the meridian / azimuthal
scalar traces and the literal physical pointwise density.

Nothing here assumes a derivative match, a coefficient map, a density equality,
integrability or positivity.  `omega075` is the honest sphere subtype element whose
underlying `E3` vector is literally `KWInterface073.n073 h (Real.sqrt (1 - h ^ 2))`.
-/
import MeridianDensity074
import CPhysDeriv

set_option autoImplicit false

noncomputable section

namespace KWDeriv075

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The meridian half-width -/

/-- `s = √(1 - h²)`: literally `KWCompact061.sCurve061`. -/
noncomputable abbrev s075 (h : ℝ) : ℝ := Real.sqrt (1 - h ^ 2)

theorem s075_eq_sCurve061 (h : ℝ) : s075 h = KWCompact061.sCurve061 h := rfl

theorem s075_sq {h : ℝ} (hh1 : h < 1) (hh0 : 0 < h) : (s075 h) ^ 2 = 1 - h ^ 2 := by
  have : (0:ℝ) ≤ 1 - h ^ 2 := by nlinarith
  exact Real.sq_sqrt this

theorem s075_pos {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) : 0 < s075 h := by
  have : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  exact Real.sqrt_pos.mpr this

/-! ## 2. The actual sphere point -/

theorem n073_norm_eq_one {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ‖n073 h (s075 h)‖ = 1 := by
  have hs2 : (s075 h) ^ 2 = 1 - h ^ 2 := s075_sq hh1 hh0
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖n073 h (s075 h) i‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_three, n073_zero, n073_one, n073_two, Real.norm_eq_abs, sq_abs]
    rw [hs2]; ring
  rw [hsum, Real.sqrt_one]

/-- **The actual sphere point of the plan.**  Its underlying vector is literally
`n073 h (√(1-h²))`; the subtype proof carries no mathematical content. -/
noncomputable def omega075 {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) : sphere (0 : E3) 1 :=
  ⟨n073 h (s075 h), by
    simpa [mem_sphere_zero_iff_norm] using n073_norm_eq_one hh0 hh1⟩

@[simp] theorem omega075_coe {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ((omega075 hh0 hh1 : sphere (0 : E3) 1) : E3) = n073 h (s075 h) := rfl

@[simp] theorem omega075_zero {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ((omega075 hh0 hh1 : sphere (0 : E3) 1) : E3) 0 = s075 h := rfl
@[simp] theorem omega075_one {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ((omega075 hh0 hh1 : sphere (0 : E3) 1) : E3) 1 = 0 := rfl
@[simp] theorem omega075_two {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ((omega075 hh0 hh1 : sphere (0 : E3) 1) : E3) 2 = h := rfl

/-- The polar point of `omega075` is literally the scaled `meridian070` point. -/
theorem polarR_omega075 {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (r : ℝ) :
    KWPhysPolar.polarR r (omega075 hh0 hh1) = (fun i => r * meridian070 h i) := by
  funext i
  fin_cases i <;> rfl

/-! ## 3. The two scalar trace curves (exact abbreviations) -/

/-- The meridian trace of an ambient scalar at fixed radius. -/
noncomputable def F075 (f : SpatialPoint → ℝ) (r : ℝ) : ℝ → ℝ :=
  fun t => f (fun i => r * meridian070 t i)

/-- The azimuthal trace of an ambient scalar at fixed radius and height. -/
noncomputable def G075 (f : SpatialPoint → ℝ) (r h : ℝ) : ℝ → ℝ :=
  fun φ => f (fun i => r * rot070 φ (meridian070 h) i)

theorem G075_zero (f : SpatialPoint → ℝ) (r h : ℝ) :
    G075 f r h 0 = F075 f r h := by
  simp only [G075, F075]
  congr 1
  funext i
  fin_cases i <;> simp [rot070, meridian070]

/-! ## 4. The literal physical pointwise density -/

/-- `W(v) = S v r w + R042 ω (valueOutput v r w)`, the literal plan expression. -/
noncomputable def W075 (v : SliceCorrection) (r : ℝ) (w : sphere (0 : E3) 1) : ValueVec :=
  KWSingular035.S v r w + KWFull042.R042 (w : E3) (KWValueCarrier.valueOutput v r w)

/-- `E(v) = ‖W(v)‖² + ⟪Γ(ω) W(v), value(v)⟫`, with the ACTUAL Hilbert norm and inner
product of `ValueVec`, never a Pi supremum norm. -/
noncomputable def E075 (v : SliceCorrection) (r : ℝ) (w : sphere (0 : E3) 1) : ℝ :=
  ‖W075 v r w‖ ^ 2
    + (@inner ℝ _ _ (KWAngularOperator.gammaFiber (w : E3) (W075 v r w))
        (KWValueCarrier.valueOutput v r w))

/-- The summed physical density of the selected pair at one height. -/
noncomputable def physicalDensity075 (vR vI : SliceCorrection) (r : ℝ) {h : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) : ℝ :=
  E075 vR r (omega075 hh0 hh1) + E075 vI r (omega075 hh0 hh1)

/-! ## 5. The mode hypothesis is applicable at the meridian point -/

theorem meridian_unit {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    (∑ i : Fin 3, (meridian070 h i) ^ 2) = 1 := by
  have hs2 : (s075 h) ^ 2 = 1 - h ^ 2 := s075_sq hh1 hh0
  simp only [Fin.sum_univ_three, meridian070_zero, meridian070_one, meridian070_two]
  rw [← s075_eq_sCurve061, hs2]; ring

end KWDeriv075

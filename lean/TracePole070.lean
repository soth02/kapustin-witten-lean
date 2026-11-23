/-
Packet 070, helper lane C: the ACTUAL Cartesian pole chart of the actual angular trace.

Clause 3 of `KWPole066.D1Spec066` for `KWActual070.traceProfile070`.  The chart is the
literal Cartesian cap map `p = (x, y) ↦ complexAt070 vR vI (r • (x, y, sqrt (1 - x^2 - y^2)))`;
it is smooth at the pole chart point because the cap height is smooth where `1 - x^2 - y^2 ≠ 0`
and the ambient complexified field is smooth (frozen `contDiff_complexAt070`).  The
reconstruction identity is the DISCLOSED mode-one rotation law `ModeOneTrace070` applied on
the meridian; no support restriction, no vanishing order and no collar is used.
-/
import ActualTraceData070

set_option autoImplicit false

noncomputable section

namespace KWTracePole070

open KWActual070 KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports
open scoped ContDiff

/-! ### 1. The Cartesian cap point -/

/-- The actual spatial point of the Cartesian cap chart at radius `r`: the northern cap of
the sphere of radius `r`, parametrized by its two horizontal coordinates. -/
def capPoint070 (r : ℝ) (p : ℝ × ℝ) : SpatialPoint :=
  fun i => r * (![p.1, p.2, Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)] i)

/-- The explicit pole chart of the actual complexified trace. -/
def poleChart070 (vR vI : SliceCorrection) (r : ℝ) (p : ℝ × ℝ) : Fin 24 → ℂ :=
  complexAt070 vR vI (capPoint070 r p)

theorem poleChart070_eq070 (vR vI : SliceCorrection) (r : ℝ) (p : ℝ × ℝ) :
    poleChart070 vR vI r p = complexAt070 vR vI (capPoint070 r p) := rfl

/-! ### 2. Smoothness of the chart at the pole chart point -/

theorem contDiffAt_capPoint070 (r : ℝ) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (capPoint070 r) (0, 0) := by
  have hpoly : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun p : ℝ × ℝ => 1 - p.1 ^ 2 - p.2 ^ 2) ((0 : ℝ), (0 : ℝ)) :=
    (contDiffAt_const.sub (contDiffAt_fst.pow 2)).sub (contDiffAt_snd.pow 2)
  have hne : (1 : ℝ) - ((0 : ℝ), (0 : ℝ)).1 ^ 2 - ((0 : ℝ), (0 : ℝ)).2 ^ 2 ≠ 0 := by
    norm_num
  have hsqrt : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun p : ℝ × ℝ => Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)) ((0 : ℝ), (0 : ℝ)) :=
    hpoly.sqrt hne
  have h0 : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun p : ℝ × ℝ => capPoint070 r p 0) ((0 : ℝ), (0 : ℝ)) := by
    show ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => r * p.1) ((0 : ℝ), (0 : ℝ))
    exact contDiffAt_const.mul contDiffAt_fst
  have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun p : ℝ × ℝ => capPoint070 r p 1) ((0 : ℝ), (0 : ℝ)) := by
    show ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => r * p.2) ((0 : ℝ), (0 : ℝ))
    exact contDiffAt_const.mul contDiffAt_snd
  have h2 : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun p : ℝ × ℝ => capPoint070 r p 2) ((0 : ℝ), (0 : ℝ)) := by
    show ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun p : ℝ × ℝ => r * Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)) ((0 : ℝ), (0 : ℝ))
    exact contDiffAt_const.mul hsqrt
  refine contDiffAt_pi.mpr (fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem contDiffAt_poleChart070 (vR vI : SliceCorrection)
    (hR : SliceCore vR) (hI : SliceCore vI) (r : ℝ) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (poleChart070 vR vI r) (0, 0) := by
  have hcomp : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      ((fun z : SpatialPoint => complexAt070 vR vI z) ∘ (capPoint070 r)) ((0 : ℝ), (0 : ℝ)) :=
    (contDiff_complexAt070 vR vI hR hI).comp_contDiffAt _ (contDiffAt_capPoint070 r)
  exact hcomp

/-! ### 3. The cap chart along a ray is the rotated meridian -/

theorem cap_sq070 (h φ : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    1 - (KWCompact061.sCurve061 h * Real.cos φ) ^ 2
      - (KWCompact061.sCurve061 h * Real.sin φ) ^ 2 = h ^ 2 := by
  have hs2 : KWCompact061.sCurve061 h ^ 2 = 1 - h ^ 2 := KWCompact061.sCurve061_sq hh0 hh1
  have htrig : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hsc : (KWCompact061.sCurve061 h * Real.cos φ) ^ 2
      + (KWCompact061.sCurve061 h * Real.sin φ) ^ 2 = KWCompact061.sCurve061 h ^ 2 := by
    calc (KWCompact061.sCurve061 h * Real.cos φ) ^ 2
          + (KWCompact061.sCurve061 h * Real.sin φ) ^ 2
        = KWCompact061.sCurve061 h ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = KWCompact061.sCurve061 h ^ 2 := by rw [htrig]; ring
  linarith [hsc, hs2]

theorem capPoint_ray070 (r h φ : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    capPoint070 r (KWCompact061.sCurve061 h * Real.cos φ,
        KWCompact061.sCurve061 h * Real.sin φ)
      = (fun i => r * rot070 φ (meridian070 h) i) := by
  have hsqrt : Real.sqrt (1 - (KWCompact061.sCurve061 h * Real.cos φ) ^ 2
      - (KWCompact061.sCurve061 h * Real.sin φ) ^ 2) = h := by
    rw [cap_sq070 h φ hh0 hh1]
    exact Real.sqrt_sq hh0.le
  funext i
  fin_cases i
  · show r * (KWCompact061.sCurve061 h * Real.cos φ)
        = r * (Real.cos φ * KWCompact061.sCurve061 h - Real.sin φ * 0)
    ring
  · show r * (KWCompact061.sCurve061 h * Real.sin φ)
        = r * (Real.sin φ * KWCompact061.sCurve061 h + Real.cos φ * 0)
    ring
  · show r * Real.sqrt (1 - (KWCompact061.sCurve061 h * Real.cos φ) ^ 2
        - (KWCompact061.sCurve061 h * Real.sin φ) ^ 2) = r * h
    rw [hsqrt]

/-! ### 4. The meridian is a unit vector of the open upper hemisphere -/

theorem meridian_unit070 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    (∑ i, meridian070 h i ^ 2) = 1 := by
  have hs2 : KWCompact061.sCurve061 h ^ 2 = 1 - h ^ 2 := KWCompact061.sCurve061_sq hh0 hh1
  rw [Fin.sum_univ_three, meridian070_zero, meridian070_one, meridian070_two, hs2]
  ring

/-! ### 5. Clause 3 of `KWPole066.D1Spec066` for the actual trace profile -/

theorem traceProfile070_pole
    (vR vI : KWA3StaticSlices.SliceCorrection)
    (hR : KWA3SliceCore.SliceCore vR) (hI : KWA3SliceCore.SliceCore vI)
    (r : ℝ) (hr : 0 < r) (hm : KWActual070.ModeOneTrace070 vR vI r) :
    ∃ (ε : ℝ) (F : ℝ × ℝ → Fin 24 → ℂ), 0 < ε ∧ ContDiffAt ℝ (⊤ : ℕ∞) F (0, 0) ∧
      ∀ h ∈ Set.Ioo (0 : ℝ) 1, KWCompact061.sCurve061 h < ε → ∀ φ : ℝ,
        F (KWCompact061.sCurve061 h * Real.cos φ, KWCompact061.sCurve061 h * Real.sin φ)
          = KWPole066.Xi066 φ (KWActual070.traceProfile070 vR vI r h) := by
  refine ⟨1 / 2, poleChart070 vR vI r, by norm_num,
    contDiffAt_poleChart070 vR vI hR hI r, ?_⟩
  intro h hh _hε φ
  obtain ⟨hh0, hh1⟩ := hh
  have hpos : 0 < meridian070 h 2 := by rw [meridian070_two]; exact hh0
  have hrot := hm (meridian070 h) (meridian_unit070 h hh0 hh1) hpos φ
  have hchart : poleChart070 vR vI r (KWCompact061.sCurve061 h * Real.cos φ,
      KWCompact061.sCurve061 h * Real.sin φ)
      = X070 vR vI r (rot070 φ (meridian070 h)) :=
    congrArg (complexAt070 vR vI) (capPoint_ray070 r h φ hh0 hh1)
  rw [hchart, hrot]
  rfl

end KWTracePole070

#print axioms KWTracePole070.traceProfile070_pole

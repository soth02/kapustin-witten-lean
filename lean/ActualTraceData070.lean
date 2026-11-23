/-
Packet 070 parent interface: the ACTUAL physical trace data.

This module fixes, once and for all, the coordinate interface between the actual
three-dimensional core slices of the KW model (`KWA3SliceCore.SliceCore`, the literal
24 slot coefficients `KWCSliceJets.sliceCoefficient`) and the complex 24-component
profile language of packets 066/067/069.

Nothing here assumes smoothness of a profile, a collar, a pole extension, a derivative
bound, integrability or an energy sign.  `ModeOneTrace070` is a DISCLOSED selected-mode
hypothesis: it says the complexified angular trace of the given pair of actual real
fields obeys the positive charge-one rotation law of `KWPole066.Xi066`.  It is NOT a
claim that arbitrary core fields satisfy it, and no Fourier projection is constructed.
-/
import CSliceJets
import D1ImproperEnergy069

set_option autoImplicit false

noncomputable section

namespace KWActual070

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports
open KWStaticKWAlgebra
open scoped ContDiff

/-! ## 1. The literal 24-slot index map

`slot070 j = (field, component, Lie)` with `field = j / 12`, `component = (j / 3) % 4`
and `Lie = j % 3`.  Field 0 is the first (`a`) correction slot `v.1`, field 1 the second
(`b`) slot `v.2`; each of `a0,a1,a2,a3` and `b0,b1,b2,b3` carries its three Lie
coordinates.  This is the frozen 043 slot order restricted to the 24 value slots. -/

noncomputable def slot070 (j : Fin 24) : Slot :=
  (⟨j.val / 12, by have := j.isLt; omega⟩,
   ⟨(j.val / 3) % 4, by omega⟩,
   ⟨j.val % 3, by omega⟩)

@[simp] theorem slot070_field (j : Fin 24) : (slot070 j).1.val = j.val / 12 := rfl
@[simp] theorem slot070_comp (j : Fin 24) : (slot070 j).2.1.val = (j.val / 3) % 4 := rfl
@[simp] theorem slot070_lie (j : Fin 24) : (slot070 j).2.2.val = j.val % 3 := rfl

/-- The inverse index, `j = 3 * (4 * field + component) + Lie`. -/
noncomputable def slotIdx070 (s : Slot) : Fin 24 :=
  ⟨3 * (4 * s.1.val + s.2.1.val) + s.2.2.val, by
    have h1 := s.1.isLt; have h2 := s.2.1.isLt; have h3 := s.2.2.isLt; omega⟩

theorem slot070_roundtrip (j : Fin 24) :
    3 * (4 * (slot070 j).1.val + (slot070 j).2.1.val) + (slot070 j).2.2.val = j.val := by
  have := j.isLt
  simp only [slot070_field, slot070_comp, slot070_lie]
  omega

theorem slotIdx070_slot070 (j : Fin 24) : slotIdx070 (slot070 j) = j :=
  Fin.ext (slot070_roundtrip j)

theorem slot070_slotIdx070 (s : Slot) : slot070 (slotIdx070 s) = s := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := s
  simp only [slot070, slotIdx070, Prod.mk.injEq, Fin.mk.injEq]
  refine ⟨by omega, by omega, by omega⟩

theorem slot070_injective : Function.Injective slot070 := by
  intro a b hab
  have ha := slot070_roundtrip a
  rw [hab] at ha
  exact Fin.ext (ha.symm.trans (slot070_roundtrip b))

/-! ## 2. Actual coefficient evaluation -/

theorem coeff070_fst (v : SliceCorrection) (z : SpatialPoint) (j : Fin 24)
    (hj : j.val < 12) :
    sliceCoefficient v z (slot070 j) = v.1 z (slot070 j).2.1 (slot070 j).2.2 := by
  have h0 : (slot070 j).1 = 0 := Fin.ext (by simpa [slot070_field] using Nat.div_eq_of_lt hj)
  simp [sliceCoefficient, h0]

theorem coeff070_snd (v : SliceCorrection) (z : SpatialPoint) (j : Fin 24)
    (hj : 12 ≤ j.val) :
    sliceCoefficient v z (slot070 j) = v.2 z (slot070 j).2.1 (slot070 j).2.2 := by
  have hlt := j.isLt
  have h0 : (slot070 j).1 ≠ 0 := by
    intro h
    have : (slot070 j).1.val = 0 := by rw [h]; rfl
    rw [slot070_field] at this
    omega
  simp [sliceCoefficient, h0]

/-! ## 3. Smoothness of the ambient actual field -/

theorem contDiff_evalFst070 (i : Fin 4) (k : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : Fields × Fields => w.1 i k) :=
  ((contDiff_apply ℝ ℝ k).comp (contDiff_apply ℝ (Fin 3 → ℝ) i)).comp contDiff_fst

theorem contDiff_evalSnd070 (i : Fin 4) (k : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : Fields × Fields => w.2 i k) :=
  ((contDiff_apply ℝ ℝ k).comp (contDiff_apply ℝ (Fin 3 → ℝ) i)).comp contDiff_snd

/-- Every one of the 24 actual slot coefficients of a core slice is a smooth function
of the spatial point.  Only the smoothness clause of `SliceCore` is used. -/
theorem contDiff_coeff070 (v : SliceCorrection) (hv : SliceCore v) (s : Slot) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => sliceCoefficient v z s) := by
  by_cases hs : s.1 = 0
  · have he : (fun z : SpatialPoint => sliceCoefficient v z s)
        = (fun w : Fields × Fields => w.1 s.2.1 s.2.2) ∘ (sliceValue v) := by
      funext z; simp [sliceCoefficient, sliceValue, hs]
    rw [he]
    exact (contDiff_evalFst070 s.2.1 s.2.2).comp hv.1
  · have he : (fun z : SpatialPoint => sliceCoefficient v z s)
        = (fun w : Fields × Fields => w.2 s.2.1 s.2.2) ∘ (sliceValue v) := by
      funext z; simp [sliceCoefficient, sliceValue, hs]
    rw [he]
    exact (contDiff_evalSnd070 s.2.1 s.2.2).comp hv.1

/-! ## 4. The complexified actual trace -/

/-- The complexification of the two actual real fields at one spatial point. -/
def complexAt070 (vR vI : SliceCorrection) (z : SpatialPoint) (j : Fin 24) : ℂ :=
  (sliceCoefficient vR z (slot070 j) : ℂ) + Complex.I * (sliceCoefficient vI z (slot070 j) : ℂ)

/-- **The shared ambient smoothness lemma.**  The complexified 24-component field is a
smooth function of the actual spatial point.  Only the `ContDiff` clause of `SliceCore`
is used; no support, mode or profile hypothesis enters. -/
theorem contDiff_complexAt070 (vR vI : SliceCorrection)
    (hR : SliceCore vR) (hI : SliceCore vI) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => complexAt070 vR vI z) := by
  refine contDiff_pi.mpr (fun j => ?_)
  have hr : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => ((sliceCoefficient vR z (slot070 j) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff).comp (contDiff_coeff070 vR hR (slot070 j))
  have hi : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => ((sliceCoefficient vI z (slot070 j) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff).comp (contDiff_coeff070 vI hI (slot070 j))
  exact hr.add (contDiff_const.mul hi)

/-- The UNWEIGHTED angular trace at the fixed sampling radius `r`.  There is deliberately
no radial normalization factor here. -/
def X070 (vR vI : SliceCorrection) (r : ℝ) (n : SpatialPoint) : Fin 24 → ℂ :=
  complexAt070 vR vI (fun i => r * n i)

@[simp] theorem X070_apply (vR vI : SliceCorrection) (r : ℝ) (n : SpatialPoint) (j : Fin 24) :
    X070 vR vI r n j
      = (sliceCoefficient vR (fun i => r * n i) (slot070 j) : ℂ)
        + Complex.I * (sliceCoefficient vI (fun i => r * n i) (slot070 j) : ℂ) := rfl

/-- The meridian through the pole: the unit vector of height `h` in the `x`-`z` plane. -/
def meridian070 (h : ℝ) : SpatialPoint := ![KWCompact061.sCurve061 h, 0, h]

@[simp] theorem meridian070_zero (h : ℝ) : meridian070 h 0 = KWCompact061.sCurve061 h := rfl
@[simp] theorem meridian070_one (h : ℝ) : meridian070 h 1 = 0 := rfl
@[simp] theorem meridian070_two (h : ℝ) : meridian070 h 2 = h := rfl

/-- The meridian profile of the actual trace: the object that must live in `D1Spec066`. -/
def traceProfile070 (vR vI : SliceCorrection) (r : ℝ) : ℝ → Fin 24 → ℂ :=
  fun h => X070 vR vI r (meridian070 h)

/-- The literal rotation about the height axis. -/
def rot070 (φ : ℝ) (n : SpatialPoint) : SpatialPoint :=
  ![Real.cos φ * n 0 - Real.sin φ * n 1, Real.sin φ * n 0 + Real.cos φ * n 1, n 2]

@[simp] theorem rot070_zero (φ : ℝ) (n : SpatialPoint) :
    rot070 φ n 0 = Real.cos φ * n 0 - Real.sin φ * n 1 := rfl
@[simp] theorem rot070_one (φ : ℝ) (n : SpatialPoint) :
    rot070 φ n 1 = Real.sin φ * n 0 + Real.cos φ * n 1 := rfl
@[simp] theorem rot070_two (φ : ℝ) (n : SpatialPoint) : rot070 φ n 2 = n 2 := rfl

/-- **The disclosed selected-mode hypothesis.**  On the open upper unit sphere the
complexified trace transforms under the positive charge-one law `Xi066`.  The pole is
deliberately inside the domain closure; no support restriction is imposed. -/
def ModeOneTrace070 (vR vI : SliceCorrection) (r : ℝ) : Prop :=
  ∀ n : SpatialPoint, (∑ i, n i ^ 2) = 1 → 0 < n 2 → ∀ φ : ℝ,
    X070 vR vI r (rot070 φ n) = KWPole066.Xi066 φ (X070 vR vI r n)

end KWActual070

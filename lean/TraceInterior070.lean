/-
Packet 070 lane A: interior smoothness of the actual meridian trace profile.

Clause 1 of `KWPole066.D1Spec066` for `KWActual070.traceProfile070`.  The only
hypotheses are the two `SliceCore` smoothness clauses; the disclosed selected-mode
hypothesis `ModeOneTrace070` is NOT used, and no positivity of the radius `r` is
assumed.
-/
import ActualTraceData070

set_option autoImplicit false

noncomputable section

namespace KWTraceInterior070

open KWActual070 KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports
open scoped ContDiff

/-- On the open interior the meridian height gives a nonvanishing square argument. -/
theorem one_sub_sq_ne_zero {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) : (1 : ℝ) - h ^ 2 ≠ 0 := by
  have h0 : (0 : ℝ) < h := hh.1
  have h1 : h < 1 := hh.2
  have : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  exact ne_of_gt this

/-- The polynomial `h ↦ 1 - h ^ 2` is smooth. -/
theorem contDiff_oneSubSq : ContDiff ℝ (∞ : WithTop ℕ∞) (fun h : ℝ => 1 - h ^ 2) :=
  contDiff_const.sub (contDiff_id.pow 2)

/-- The horizontal meridian component is smooth on the open interior. -/
theorem contDiffOn_sCurve :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun h : ℝ => Real.sqrt (1 - h ^ 2)) (Set.Ioo (0 : ℝ) 1) :=
  (contDiff_oneSubSq.contDiffOn).sqrt (fun _ hx => one_sub_sq_ne_zero hx)

/-- The sampled meridian curve into the actual spatial point space is smooth on the
open interior.  `SpatialPoint` carries the Pi norm, so `contDiffOn_pi` applies. -/
theorem contDiffOn_curve070 (r : ℝ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun h : ℝ => (fun i => r * meridian070 h i : SpatialPoint)) (Set.Ioo (0 : ℝ) 1) := by
  refine contDiffOn_pi.mpr (fun i => ?_)
  fin_cases i
  · show ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun h : ℝ => r * Real.sqrt (1 - h ^ 2))
      (Set.Ioo (0 : ℝ) 1)
    exact contDiffOn_const.mul contDiffOn_sCurve
  · show ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun h : ℝ => r * (0 : ℝ)) (Set.Ioo (0 : ℝ) 1)
    exact contDiffOn_const.mul contDiffOn_const
  · show ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun h : ℝ => r * h) (Set.Ioo (0 : ℝ) 1)
    exact contDiffOn_const.mul contDiffOn_id

/-- **Clause 1 of `KWPole066.D1Spec066` for the actual trace.**  The meridian profile of
the complexified actual angular trace is smooth on the open interior `(0,1)`.  Only the
`ContDiff` clauses of the two `SliceCore` hypotheses are used. -/
theorem traceProfile070_contDiffOn
    (vR vI : KWA3StaticSlices.SliceCorrection)
    (hR : KWA3SliceCore.SliceCore vR) (hI : KWA3SliceCore.SliceCore vI)
    (r : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (KWActual070.traceProfile070 vR vI r) (Set.Ioo (0 : ℝ) 1) :=
  (KWActual070.contDiff_complexAt070 vR vI hR hI).comp_contDiffOn (contDiffOn_curve070 r)

end KWTraceInterior070

#check @KWTraceInterior070.traceProfile070_contDiffOn
#print axioms KWTraceInterior070.traceProfile070_contDiffOn

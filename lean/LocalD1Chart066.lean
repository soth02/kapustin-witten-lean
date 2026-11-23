/-
Packet 066, lane C -- LOCAL CHART SUPPLIER for the frozen `D1Spec066` clause 3.

This module supplies three purely topological / filter facts about the realification of a
smooth complex Cartesian reconstruction near the pole chart point:

  * `continuous_realify066` -- the frozen realification `Fin 24 -> C  ->  Fin 48 -> R` is
    continuous (each of the 48 accepted `cat055` slots is a `Complex.re` or `Complex.im` of a
    coordinate projection);
  * `realify_chart_continuousAt066` -- a `ContDiffAt` reconstruction realifies to a
    `ContinuousAt` reconstruction at the chart point `(0, 0)`;
  * `eventually_chart_rec066` -- along EVERY fixed ray, the local-radius side condition
    `sCurve061 t < eps` and the interior condition `t in Ioo 0 1` hold EVENTUALLY on the left
    filter at the pole, so the realified reconstruction identity holds eventually there.

SCOPE.  Nothing here relates the finite rotation `Uc066` to the exponential `ExpU066`; the
phase reconstruction `Xi066` is used only as an opaque right-hand side.  No flow equation, no
boundary limit and no projector statement is proved or assumed.  The interior and radius side
conditions are DERIVED from the filter, never assumed globally.
-/
import ComplexPoleData066
import MeridianAdmission064

set_option autoImplicit false

namespace KWPole066

open Filter Topology KWDensity055

/-! ### 1. Continuity of the frozen realification. -/

/-- The frozen realification is continuous: slot `a` of `cat055 (re z) (im z)` is either
`(z j).re` or `(z j).im`, each a continuous real part of a coordinate projection. -/
theorem continuous_realify066 : Continuous realify066 := by
  have hre : ∀ j : Fin 24, Continuous (fun z : Fin 24 → ℂ => (z j).re) := fun j =>
    Complex.continuous_re.comp (continuous_apply j)
  have him : ∀ j : Fin 24, Continuous (fun z : Fin 24 → ℂ => (z j).im) := fun j =>
    Complex.continuous_im.comp (continuous_apply j)
  refine continuous_pi fun a => ?_
  fin_cases a
  · exact hre 0
  · exact hre 1
  · exact hre 2
  · exact hre 3
  · exact hre 4
  · exact hre 5
  · exact hre 6
  · exact hre 7
  · exact hre 8
  · exact hre 9
  · exact hre 10
  · exact hre 11
  · exact hre 12
  · exact hre 13
  · exact hre 14
  · exact hre 15
  · exact hre 16
  · exact hre 17
  · exact hre 18
  · exact hre 19
  · exact hre 20
  · exact hre 21
  · exact hre 22
  · exact hre 23
  · exact him 0
  · exact him 1
  · exact him 2
  · exact him 3
  · exact him 4
  · exact him 5
  · exact him 6
  · exact him 7
  · exact him 8
  · exact him 9
  · exact him 10
  · exact him 11
  · exact him 12
  · exact him 13
  · exact him 14
  · exact him 15
  · exact him 16
  · exact him 17
  · exact him 18
  · exact him 19
  · exact him 20
  · exact him 21
  · exact him 22
  · exact him 23

/-! ### 2. The realified chart is continuous at the pole chart point. -/

/-- The realified chart is continuous at the pole chart point. -/
theorem realify_chart_continuousAt066
    (F : ℝ × ℝ → Fin 24 → ℂ) (hF : ContDiffAt ℝ (⊤ : ℕ∞) F (0, 0)) :
    ContinuousAt (fun p => realify066 (F p)) (0, 0) :=
  (continuous_realify066.continuousAt).comp hF.continuousAt

/-! ### 3. The ray reconstruction identity holds eventually at the pole. -/

/-- Along EVERY fixed ray the local radius hypothesis is eventually satisfied, so the
reconstruction identity holds eventually along the left filter at the pole. -/
theorem eventually_chart_rec066
    (ζ : ℝ → Fin 24 → ℂ) (ε : ℝ) (hε : 0 < ε) (F : ℝ × ℝ → Fin 24 → ℂ)
    (hrec : ∀ h ∈ Set.Ioo (0 : ℝ) 1, KWCompact061.sCurve061 h < ε → ∀ φ : ℝ,
      F (KWCompact061.sCurve061 h * Real.cos φ, KWCompact061.sCurve061 h * Real.sin φ)
        = Xi066 φ (ζ h))
    (φ : ℝ) :
    ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
      (fun p => realify066 (F p))
          (KWCompact061.sCurve061 t * Real.cos φ, KWCompact061.sCurve061 t * Real.sin φ)
        = realify066 (Xi066 φ (ζ t)) := by
  have hlt : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), t ∈ Set.Iio (1 : ℝ) :=
    self_mem_nhdsWithin
  have hpos : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), (0 : ℝ) < t :=
    (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hrad : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), KWCompact061.sCurve061 t < ε :=
    KWMeridian064.tendsto_sCurve061_pole064.eventually (gt_mem_nhds hε)
  filter_upwards [hlt, hpos, hrad] with t ht1 ht0 hts
  exact congrArg realify066 (hrec t (Set.mem_Ioo.mpr ⟨ht0, Set.mem_Iio.mp ht1⟩) hts φ)

end KWPole066

#print axioms KWPole066.continuous_realify066
#print axioms KWPole066.realify_chart_continuousAt066
#print axioms KWPole066.eventually_chart_rec066

/-
Packet 066 PRIMARY TARGET.

Every profile in the written smooth complex pole domain `D1Spec066` satisfies the boundary
conclusion of the accepted 065 chart theorem.  The bridge has exactly three pieces:

  * `hasDerivAt_Uc066` (lane A) -- the complexified FINITE rotation solves `z' = Jc066 z`;
  * `expU_eq_Uc066` (parent, integrating factor) -- therefore the ACTUAL Banach-algebra
    exponential `ExpU066` in the domain predicate IS that finite rotation, unconditionally;
  * `realify_finite_phase066` (lane B) -- realifying the finite rotation followed by the
    positive phase `e^{i φ}` reproduces the accepted literal rotation `R065`.

Lane C turns clause 3 of `D1Spec066` into the continuity and all-angle eventual-reconstruction
hypotheses of `KWPole065.chart_boundary_tendsto065`, with `t ∈ Ioo 0 1` and `sCurve061 t < ε`
supplied by the left filter at the pole and never assumed globally.

SCOPE.  `D1Spec066` is a PROFILE domain: a written smoothness/collar/pole-chart condition on
`ζ : ℝ → Fin 24 → ℂ`.  Nothing here shows that physical KW fields produce such a `ζ`, and nothing
here is about the global energy integral.  See `DOMAIN-MAP066.md`.
-/
import ExpComparison066
import ComplexRotation066
import LocalD1Chart066
import ChartBoundary065

set_option autoImplicit false

namespace KWPole066

open Filter Topology KWDensity055 KWProjector054 KWPole065

/-! ### The actual exponential reconstruction identity, realified. -/

/-- Joining the exponential comparison with the phase realification: the realification of the
literal exponential pole reconstruction IS the accepted finite rotation `R065`. -/
theorem realify_Xi066 (φ : ℝ) (z : Fin 24 → ℂ) :
    realify066 (Xi066 φ z) = R065 φ (realify066 z) := by
  rw [Xi066_eq_finite066, realify_finite_phase066]

/-! ### Clause 3 of the domain supplies the accepted chart hypotheses. -/

/-- From a clause-3 witness, the realified chart satisfies the accepted 065 all-angle eventual
reconstruction hypothesis verbatim. -/
theorem d1_chart_rec066
    (ζ : ℝ → Fin 24 → ℂ) (ε : ℝ) (hε : 0 < ε) (F : ℝ × ℝ → Fin 24 → ℂ)
    (hrec : ∀ h ∈ Set.Ioo (0 : ℝ) 1, KWCompact061.sCurve061 h < ε → ∀ φ : ℝ,
      F (KWCompact061.sCurve061 h * Real.cos φ, KWCompact061.sCurve061 h * Real.sin φ)
        = Xi066 φ (ζ h))
    (φ : ℝ) :
    ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
      (fun p => realify066 (F p))
          (KWCompact061.sCurve061 t * Real.cos φ, KWCompact061.sCurve061 t * Real.sin φ)
        = R065 φ (cat055 (re066 (ζ t)) (im066 (ζ t))) := by
  filter_upwards [eventually_chart_rec066 ζ ε hε F hrec φ] with t ht
  rw [ht, realify_Xi066]
  rfl

/-! ### The primary target. -/

/-- PRIMARY TARGET (plan 066).  Membership in the written smooth complex pole domain `D1Spec066`
is the ONLY mathematical hypothesis: no endpoint limit, no projector condition, no assumed flow
identity, no integrability and no boundary limit is assumed. -/
theorem d1_boundary_tendsto066
    (ζ : ℝ → Fin 24 → ℂ) (hζ : D1Spec066 ζ) :
    Tendsto (KWCompact061.B061 (fun t => re066 (ζ t)) (fun t => im066 (ζ t)))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  obtain ⟨-, -, ε, F, hε, hF, hrec⟩ := hζ
  exact chart_boundary_tendsto065 (fun t => re066 (ζ t)) (fun t => im066 (ζ t))
    (fun p => realify066 (F p)) (realify_chart_continuousAt066 F hF)
    (d1_chart_rec066 ζ ε hε F hrec)

/-- COMPANION TARGET (plan 066).  The realified profile converges at the pole to a single
endpoint, which is the realification of the witnessing chart's pole value `F (0,0)` and lies in
the accepted zero-frequency sector. -/
theorem d1_endpoint_project066
    (ζ : ℝ → Fin 24 → ℂ) (hζ : D1Spec066 ζ) :
    ∃ x : Fin 48 → ℝ, project054 0 x = x ∧
      Tendsto (fun t => realify066 (ζ t)) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds x) := by
  obtain ⟨-, -, ε, F, hε, hF, hrec⟩ := hζ
  obtain ⟨hP0, hcoord⟩ := chart_endpoint_project065 (fun t => re066 (ζ t))
    (fun t => im066 (ζ t)) (fun p => realify066 (F p)) (realify_chart_continuousAt066 F hF)
    (d1_chart_rec066 ζ ε hε F hrec)
  exact ⟨realify066 (F (0, 0)), hP0, tendsto_pi_nhds.2 hcoord⟩

end KWPole066

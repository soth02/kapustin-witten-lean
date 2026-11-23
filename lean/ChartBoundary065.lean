/-
Packet 065 PRIMARY TARGET.

A continuous Cartesian reconstruction `F` of the two profiles near the pole, agreeing on
EVERY ray with the literal mode-one rotation of the accepted concatenation, forces the
combined boundary expression `KWCompact061.B061 u v` to tend to zero at the pole.

The endpoint hypotheses of the accepted 064 consumer
(`KWBoundary064.total_boundary_tendsto064` -- one-sided coordinate limits `hu`, `hv` and the
zero-sector condition `hP0`) are NOT assumed here.  They are DERIVED from `hF` and `hrec`:

  * the ray at angle 0 is the meridian, so the accepted chart-continuity child
    `KWMeridian064.meridian_tendsto064` gives the coordinate limits and identifies the endpoint
    as the single pole value `F (0,0)`;
  * every OTHER ray delivers that same pole value, so the endpoint is invariant under the whole
    finite rotation `R065 φ` (lane B, `KWRay065.ray_value_of_continuous065`);
  * differentiating that invariance in `φ` at `0` kills the generator (lane C,
    `hasDerivAt_R065_zero065`), and the literal identity `-Omega065^2 = hAct054` (lane A)
    turns the generator kernel into the accepted zero-frequency sector.

SCOPE.  This is a theorem about the explicit continuous finite-rotation chart class described
by `hrec`.  It is NOT a proof that physical KW fields satisfy `hrec`; see `DOMAIN-MAP065.md`
for exactly which clauses have Lean suppliers and which remain written-only.  No
`NormedSpace.exp` equality is claimed anywhere in this packet.  The pole endpoint `F (0,0)`
is allowed to be nonzero, and `hrec` is an all-angle EVENTUAL equality whose neighbourhood
may depend on `φ`; no uniform angular neighbourhood is required.
-/
import GeneratorKernel065
import RayLimit065
import RotationFlow065
import BoundaryLimit064

set_option autoImplicit false

namespace KWPole065

open Filter Topology KWDensity055 KWProjector054

/-! ### Slot evaluation of the accepted concatenation through the frozen split -/

theorem cat055_apply_lo065 (u v : Fin 24 → ℝ) (i : Fin 24) :
    cat055 u v ⟨(i : ℕ), by have := i.isLt; omega⟩ = u i :=
  congrFun (fst065_cat055 u v) i

theorem cat055_apply_hi065 (u v : Fin 24 → ℝ) (i : Fin 24) :
    cat055 u v ⟨(i : ℕ) + 24, by have := i.isLt; omega⟩ = v i :=
  congrFun (snd065_cat055 u v) i

/-! ### Step 1.  The meridian ray identifies the endpoint and gives the coordinate limits. -/

theorem chart_coord_tendsto065
    (u v : ℝ → Fin 24 → ℝ) (F : ℝ × ℝ → Fin 48 → ℝ)
    (hF : ContinuousAt F (0, 0))
    (hrec : ∀ φ : ℝ, ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
      F (KWCompact061.sCurve061 t * Real.cos φ, KWCompact061.sCurve061 t * Real.sin φ)
        = R065 φ (cat055 (u t) (v t))) :
    ∀ i, Tendsto (fun t => cat055 (u t) (v t) i)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (F (0, 0) i)) := by
  refine KWMeridian064.meridian_tendsto064 F hF (fun t => cat055 (u t) (v t)) ?_
  filter_upwards [hrec 0] with t ht
  rw [R065_zero065] at ht
  simpa using ht.symm

/-! ### Step 2.  Every ray delivers the same pole value, so the endpoint is rotation invariant. -/

theorem endpoint_rotation_invariant065
    (u v : ℝ → Fin 24 → ℝ) (F : ℝ × ℝ → Fin 48 → ℝ)
    (hF : ContinuousAt F (0, 0))
    (hrec : ∀ φ : ℝ, ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
      F (KWCompact061.sCurve061 t * Real.cos φ, KWCompact061.sCurve061 t * Real.sin φ)
        = R065 φ (cat055 (u t) (v t)))
    (φ : ℝ) :
    R065 φ (F (0, 0)) = F (0, 0) :=
  KWRay065.ray_value_of_continuous065 F hF φ (fun t => cat055 (u t) (v t)) (F (0, 0))
    (R065 φ) (continuous_R065065 φ)
    (tendsto_pi_nhds.2 (chart_coord_tendsto065 u v F hF hrec)) (hrec φ)

/-! ### Step 3.  Invariance under the whole flow kills the generator at the endpoint. -/

theorem endpoint_omega_zero065
    (u v : ℝ → Fin 24 → ℝ) (F : ℝ × ℝ → Fin 48 → ℝ)
    (hF : ContinuousAt F (0, 0))
    (hrec : ∀ φ : ℝ, ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
      F (KWCompact061.sCurve061 t * Real.cos φ, KWCompact061.sCurve061 t * Real.sin φ)
        = R065 φ (cat055 (u t) (v t))) :
    Omega065 (F (0, 0)) = 0 := by
  have hinv := endpoint_rotation_invariant065 u v F hF hrec
  funext i
  have hc : (fun φ => R065 φ (F (0, 0)) i) = fun _ : ℝ => F (0, 0) i := by
    funext φ; rw [hinv φ]
  have hd0 : HasDerivAt (fun φ => R065 φ (F (0, 0)) i) 0 0 := by
    rw [hc]; exact hasDerivAt_const (0 : ℝ) (F (0, 0) i)
  simpa using (hasDerivAt_R065_zero065 (F (0, 0)) i).unique hd0

/-! ### Step 4.  Endpoint companion: the pole value lies in the accepted zero-frequency sector. -/

/-- COMPANION TARGET (plan 065).  Under the same two hypotheses the single pole value is fixed
by the accepted zero-sector projector, and the accepted concatenation converges to it. -/
theorem chart_endpoint_project065
    (u v : ℝ → Fin 24 → ℝ) (F : ℝ × ℝ → Fin 48 → ℝ)
    (hF : ContinuousAt F (0, 0))
    (hrec : ∀ φ : ℝ, ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
      F (KWCompact061.sCurve061 t * Real.cos φ, KWCompact061.sCurve061 t * Real.sin φ)
        = R065 φ (cat055 (u t) (v t))) :
    project054 0 (F (0, 0)) = F (0, 0) ∧
      ∀ i, Tendsto (fun t => cat055 (u t) (v t) i)
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (F (0, 0) i)) :=
  ⟨project_zero_of_omega_zero065 (endpoint_omega_zero065 u v F hF hrec),
    chart_coord_tendsto065 u v F hF hrec⟩

/-! ### Step 5.  The primary target. -/

/-- PRIMARY TARGET (plan 065).  Continuity of the reconstruction at the pole plus the all-angle
eventual reconstruction identity are the ONLY mathematical hypotheses; the endpoint limits and
the zero-frequency condition of the accepted 064 boundary theorem are derived, not assumed. -/
theorem chart_boundary_tendsto065
    (u v : ℝ → Fin 24 → ℝ) (F : ℝ × ℝ → Fin 48 → ℝ)
    (hF : ContinuousAt F (0, 0))
    (hrec : ∀ φ : ℝ, ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
      F (KWCompact061.sCurve061 t * Real.cos φ, KWCompact061.sCurve061 t * Real.sin φ)
        = R065 φ (cat055 (u t) (v t))) :
    Tendsto (KWCompact061.B061 u v) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  obtain ⟨hP0, hcoord⟩ := chart_endpoint_project065 u v F hF hrec
  refine KWBoundary064.total_boundary_tendsto064 u v (fst065 (F (0, 0))) (snd065 (F (0, 0)))
    ?_ ?_ ?_
  · intro i
    exact (hcoord ⟨(i : ℕ), by have := i.isLt; omega⟩).congr
      (fun t => cat055_apply_lo065 (u t) (v t) i)
  · intro i
    exact (hcoord ⟨(i : ℕ) + 24, by have := i.isLt; omega⟩).congr
      (fun t => cat055_apply_hi065 (u t) (v t) i)
  · rw [cat055_fst_snd]
    exact hP0

end KWPole065

#print axioms KWPole065.chart_boundary_tendsto065
#print axioms KWPole065.chart_endpoint_project065

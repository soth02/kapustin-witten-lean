/-
Packet 064, lane C -- chart-continuity child for actual-domain admission.

If a continuous Cartesian reconstruction `F : ℝ × ℝ → Fin 48 → ℝ` is continuous at the pole
chart point `(0, 0)` and the profile curve `w` agrees (eventually, as `t → 1⁻`) with the meridian
`t ↦ F (sCurve061 t, 0)`, then every coordinate of `w` converges to the pole value `F (0, 0) i`.

This is a chart-continuity lemma only.  It does not define the physical domain, does not assert
that any physical field has such an `F`, and infers no derivative, Fourier or sector statement.
-/
import CompactData061

set_option autoImplicit false

namespace KWMeridian064

open Filter Topology

/-- `s(t) = sqrt(1 - t^2) → 0` as `t → 1` from the left. -/
theorem tendsto_sCurve061_pole064 :
    Tendsto KWCompact061.sCurve061 (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  have hc : Continuous KWCompact061.sCurve061 :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have h1 : Tendsto KWCompact061.sCurve061 (nhds (1 : ℝ)) (nhds (KWCompact061.sCurve061 1)) :=
    hc.tendsto 1
  have hv : KWCompact061.sCurve061 1 = 0 := by
    simp [KWCompact061.sCurve061]
  rw [hv] at h1
  exact tendsto_nhdsWithin_of_tendsto_nhds h1

/-- Meridian admission child: a continuous reconstruction forces coordinatewise convergence of a
curve that eventually follows the meridian `t ↦ F (s(t), 0)`. -/
theorem meridian_tendsto064 (F : ℝ × ℝ → Fin 48 → ℝ) (hF : ContinuousAt F (0, 0))
    (w : ℝ → Fin 48 → ℝ)
    (hw : w =ᶠ[nhdsWithin (1 : ℝ) (Set.Iio 1)] fun t => F (KWCompact061.sCurve061 t, 0)) :
    ∀ i, Tendsto (fun t => w t i) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (F (0, 0) i)) := by
  intro i
  have hpt : Tendsto (fun t => (KWCompact061.sCurve061 t, (0 : ℝ)))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds ((0 : ℝ), (0 : ℝ))) :=
    tendsto_sCurve061_pole064.prodMk_nhds tendsto_const_nhds
  have hcomp : Tendsto (fun t => F (KWCompact061.sCurve061 t, 0))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (F (0, 0))) :=
    hF.tendsto.comp hpt
  have hi : Tendsto (fun t => F (KWCompact061.sCurve061 t, 0) i)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (F (0, 0) i)) :=
    tendsto_pi_nhds.1 hcomp i
  refine hi.congr' ?_
  exact hw.symm.fun_comp (fun x => x i)

end KWMeridian064

#print axioms KWMeridian064.meridian_tendsto064

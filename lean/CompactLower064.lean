/-
Packet 064, parent lane: the COMPACT ENERGY LOWER BOUND.

Consumes two accepted suppliers unchanged:
  * `KWCompact061.mode_one_compact_identity061` -- the actual-curve compact identity
    `∫ E = ∫ (S + residualForm061 t (w t)) + (B b - B a)` on `[a,b] ⊂ (0,1)`;
  * `KWResidual063.residual_nonneg063` -- `0 ≤ residualForm061 h x` for every original
    vector at every interior height.

The only new mathematical content is the sign of the projected squares `S061`, which comes
from `p053 t = 1 - t^2 > 0` on the interval, and the assembly.  The hypotheses of the public
theorem are EXACTLY the interval bounds, the four coordinatewise continuity hypotheses and
the two coordinatewise `HasDerivAt` hypotheses of `mode_one_compact_identity061`: no residual
or square sign, no density equality, no compact integrability and no boundary-derivative
premise remains.  The interval is oriented `a ≤ b` and `a = b` is included.  The derivative
slots `ud`, `vd` keep the identification they have in 061.
-/
import ShiftedDensity061
import ResidualSign063

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWBoundary064

open KWCompact061 KWDensity055 KWProjector054 KWPicone053 KWResidual063
open MeasureTheory intervalIntegral

/-- The projected squares are nonnegative at every interior height: the weight is
`p053 t = 1 - t^2 > 0` there and every factor is a literal square. -/
theorem S061_nonneg064 {u v ud vd : ℝ → Fin 24 → ℝ} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 ≤ S061 u v ud vd t := by
  unfold S061
  refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (p053_pos h0 h1).le (sq_nonneg _)

/-- The whole shifted integrand of the accepted compact identity is nonnegative at every
interior height: squares from lane 054/061, residual from accepted 063. -/
theorem integrand_nonneg064 {u v ud vd : ℝ → Fin 24 → ℝ} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 ≤ S061 u v ud vd t + residualForm061 t (wCurve061 u v t) :=
  add_nonneg (S061_nonneg064 h0 h1) (residual_nonneg063 t h0 h1 (wCurve061 u v t))

/-- The shifted integrand really is interval integrable under the same hypotheses, so the
value bounded below in `mode_one_compact_lower064` is the genuine Lebesgue integral and not
the totalized value of a nonintegrable function.  (Accepted 054/061 suppliers only.) -/
theorem intervalIntegrable_shifted064 {a b : ℝ} {u v ud vd : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hu : ∀ i : Fin 24, ContinuousOn (fun t => u t i) (Set.Icc a b))
    (hv : ∀ i : Fin 24, ContinuousOn (fun t => v t i) (Set.Icc a b))
    (hud : ∀ i : Fin 24, ContinuousOn (fun t => ud t i) (Set.Icc a b))
    (hvd : ∀ i : Fin 24, ContinuousOn (fun t => vd t i) (Set.Icc a b)) :
    IntervalIntegrable
      (fun t => S061 u v ud vd t + residualForm061 t (wCurve061 u v t)) volume a b := by
  have h := (intervalIntegrable_projected061 ha hab hb hu hv hud hvd).add
    (intervalIntegrable_V061 ha hab hb hu hv)
  exact h.congr (Filter.Eventually.of_forall (fun t => regroup061 u v ud vd t))

/-- PRIMARY COMPANION (plan 064).  The compact energy lower bound: on every
`[a,b] ⊂ (0,1)` the increment of the COMBINED boundary expression `B061` is bounded by the
actual density integral. -/
theorem mode_one_compact_lower064 {a b : ℝ} {u v ud vd : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hu : ∀ i : Fin 24, ContinuousOn (fun t => u t i) (Set.Icc a b))
    (hv : ∀ i : Fin 24, ContinuousOn (fun t => v t i) (Set.Icc a b))
    (hud : ∀ i : Fin 24, ContinuousOn (fun t => ud t i) (Set.Icc a b))
    (hvd : ∀ i : Fin 24, ContinuousOn (fun t => vd t i) (Set.Icc a b))
    (hdu : ∀ i : Fin 24, ∀ t ∈ Set.Icc a b, HasDerivAt (fun r => u r i) (ud t i) t)
    (hdv : ∀ i : Fin 24, ∀ t ∈ Set.Icc a b, HasDerivAt (fun r => v r i) (vd t i) t) :
    B061 u v b - B061 u v a ≤ ∫ t in a..b, E061 u v ud vd t := by
  have hid := mode_one_compact_identity061 ha hab hb hu hv hud hvd hdu hdv
  have hnn : 0 ≤ ∫ t in a..b, (S061 u v ud vd t + residualForm061 t (wCurve061 u v t)) := by
    refine intervalIntegral.integral_nonneg hab ?_
    intro t ht
    obtain ⟨h0, h1⟩ := mem_Icc_pos ha hb ht
    exact integrand_nonneg064 h0 h1
  rw [hid]
  linarith

end KWBoundary064

#print axioms KWBoundary064.S061_nonneg064
#print axioms KWBoundary064.integrand_nonneg064
#print axioms KWBoundary064.intervalIntegrable_shifted064
#print axioms KWBoundary064.mode_one_compact_lower064

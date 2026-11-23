/-
Packet 065, lane B -- fixed-ray limit child for actual-domain admission.

Generalises the accepted 064 meridian child from the single meridian direction `(s(t), 0)` to an
arbitrary FIXED ray `(s(t) * cos φ, s(t) * sin φ)` into the pole chart point `(0, 0)`.

Scope limits, stated so that no consumer over-reads these lemmas:
* `φ` is FIXED in every statement.  Nothing here is uniform in `φ`, and no statement quantifies
  over an angular neighbourhood.
* `A` is an ABSTRACT continuous self-map of `Fin 48 -> R`.  This module does not import
  `PoleRotationData065`, assumes nothing about any specific rotation `R065`, and does not assert
  that the endpoint is invariant under anything.
* These are chart-continuity lemmas only: no derivative, Fourier or sector statement is inferred.
-/
import MeridianAdmission064

set_option autoImplicit false

namespace KWRay065

open Filter Topology

/-- The fixed ray `t ↦ (s(t) cos φ, s(t) sin φ)` runs into the pole chart point `(0,0)` as
`t → 1⁻`.  Constant multiple of the accepted 064 curve limit. -/
theorem tendsto_ray065 (φ : ℝ) :
    Tendsto (fun t => (KWCompact061.sCurve061 t * Real.cos φ,
        KWCompact061.sCurve061 t * Real.sin φ))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds ((0 : ℝ), (0 : ℝ))) := by
  have hc : Tendsto (fun t => KWCompact061.sCurve061 t * Real.cos φ)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (0 * Real.cos φ)) :=
    KWMeridian064.tendsto_sCurve061_pole064.mul tendsto_const_nhds
  have hs : Tendsto (fun t => KWCompact061.sCurve061 t * Real.sin φ)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (0 * Real.sin φ)) :=
    KWMeridian064.tendsto_sCurve061_pole064.mul tendsto_const_nhds
  rw [zero_mul] at hc hs
  exact hc.prodMk_nhds hs

/-- Generic fixed-ray value lemma.  If a Cartesian reconstruction `F` is continuous at the pole
chart point, a profile curve `w` converges to `x`, an abstract continuous map `A` transports it,
and `F` along the fixed ray eventually agrees with `A ∘ w`, then `A x` is forced to be the pole
value `F (0,0)`.

This is a uniqueness-of-limits statement in the `NeBot` filter `𝓝[<] 1`; it says nothing about
any particular `A`, and in particular does not claim `A` fixes `F (0,0)` for more than the one
curve `w` and the one angle `φ` supplied. -/
theorem ray_value_of_continuous065
    (F : ℝ × ℝ → Fin 48 → ℝ) (hF : ContinuousAt F (0, 0)) (φ : ℝ)
    (w : ℝ → Fin 48 → ℝ) (x : Fin 48 → ℝ)
    (A : (Fin 48 → ℝ) → (Fin 48 → ℝ)) (hA : Continuous A)
    (hw : Tendsto w (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds x))
    (heq : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
      F (KWCompact061.sCurve061 t * Real.cos φ, KWCompact061.sCurve061 t * Real.sin φ)
        = A (w t)) :
    A x = F (0, 0) := by
  have hL : Tendsto (fun t => A (w t)) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (A x)) :=
    (hA.tendsto x).comp hw
  have hR : Tendsto (fun t => F (KWCompact061.sCurve061 t * Real.cos φ,
        KWCompact061.sCurve061 t * Real.sin φ))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (F (0, 0))) :=
    hF.tendsto.comp (tendsto_ray065 φ)
  have hR' : Tendsto (fun t => A (w t)) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (F (0, 0))) :=
    hR.congr' heq
  exact tendsto_nhds_unique hL hR'

/-- Coordinatewise convergence gives convergence in `Fin 48 → ℝ`; the accepted 064 consumer
speaks coordinatewise, this is the bridge into `ray_value_of_continuous065`. -/
theorem tendsto_of_coord065 {w : ℝ → Fin 48 → ℝ} {x : Fin 48 → ℝ}
    (h : ∀ i, Tendsto (fun t => w t i) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (x i))) :
    Tendsto w (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds x) :=
  tendsto_pi_nhds.2 h

/-- Converse of `tendsto_of_coord065`. -/
theorem coord_of_tendsto065 {w : ℝ → Fin 48 → ℝ} {x : Fin 48 → ℝ}
    (h : Tendsto w (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds x)) :
    ∀ i, Tendsto (fun t => w t i) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (x i)) :=
  tendsto_pi_nhds.1 h

/-- Non-vacuity control for `ray_value_of_continuous065`: its hypothesis bundle is satisfiable
for every fixed `φ`, with a NON-constant curve `w`, a NON-identity continuous map `A`, a nonzero
endpoint `x` and a nonzero pole value `F (0,0)`.  A mutation control cannot detect a vacuous
hypothesis bundle, so this exhibits an explicit instance instead. -/
theorem ray_hypotheses_nonvacuous065 (φ : ℝ) :
    ∃ (F : ℝ × ℝ → Fin 48 → ℝ) (w : ℝ → Fin 48 → ℝ) (x : Fin 48 → ℝ)
      (A : (Fin 48 → ℝ) → (Fin 48 → ℝ)),
      ContinuousAt F (0, 0) ∧ Continuous A ∧
      Tendsto w (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds x) ∧
      (∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
        F (KWCompact061.sCurve061 t * Real.cos φ, KWCompact061.sCurve061 t * Real.sin φ)
          = A (w t)) ∧
      A ≠ id ∧ x ≠ 0 ∧ F (0, 0) ≠ 0 := by
  refine ⟨fun p => fun _ => 1 + p.1 + p.2,
    fun t => fun _ => -(1 + KWCompact061.sCurve061 t * Real.cos φ
      + KWCompact061.sCurve061 t * Real.sin φ),
    fun _ => (-1 : ℝ), fun y => -y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_pi fun _ =>
      (continuous_const.add continuous_fst).add continuous_snd).continuousAt
  · exact continuous_neg
  · refine tendsto_pi_nhds.2 fun i => ?_
    have h0 : Tendsto (fun t => (1 : ℝ) + KWCompact061.sCurve061 t * Real.cos φ
        + KWCompact061.sCurve061 t * Real.sin φ)
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (1 + 0 * Real.cos φ + 0 * Real.sin φ)) :=
      (tendsto_const_nhds.add
        (KWMeridian064.tendsto_sCurve061_pole064.mul tendsto_const_nhds)).add
        (KWMeridian064.tendsto_sCurve061_pole064.mul tendsto_const_nhds)
    have h1 : (1 : ℝ) + 0 * Real.cos φ + 0 * Real.sin φ = 1 := by ring
    rw [h1] at h0
    have h2 := h0.neg
    simpa using h2
  · refine Filter.Eventually.of_forall fun t => ?_
    funext i
    simp
  · intro h
    have h1 := congrFun (congrFun h (fun _ => (1 : ℝ))) 0
    norm_num at h1
  · intro h
    have h1 := congrFun h 0
    norm_num at h1
  · intro h
    have h1 := congrFun h 0
    norm_num at h1

end KWRay065

#print axioms KWRay065.tendsto_ray065
#print axioms KWRay065.ray_value_of_continuous065
#print axioms KWRay065.tendsto_of_coord065
#print axioms KWRay065.coord_of_tendsto065
#print axioms KWRay065.ray_hypotheses_nonvacuous065

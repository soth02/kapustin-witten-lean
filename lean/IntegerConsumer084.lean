/-
Packet 084 parent consumer, part 1: the two EXACT compatibility identities

  `pairProj084 1 p    = KWOpposite083.plusPair083 p`
  `pairProj084 (-1) p = KWOpposite083.minusPair083 p`

as literal `Pair084` equalities (not merely equalities of the underlying
`SpatialPoint → Fin 24 → ℂ` functions), and the conjugation transport they need.

The negative case is proved by honest conjugation through the interval Bochner
integral and the accepted 081 unpacking, using the accepted 083 conjugate-action
theorem `KWConjAction083.Xi066_C083_083`.  Nothing is asserted about "projectors
onto a sector" in general.
-/
import IntegerData084
import ProjectionConsumer082
import ConjugateAction083

set_option autoImplicit false

noncomputable section

namespace KWConsumer084

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084
open scoped ContDiff

/-! ## 1. Winding `+1` is literally the accepted packet-082 projector. -/

theorem xi084_one084 (θ : ℝ) (X : Fin 24 → ℂ) : Xi084 1 θ X = KWPole066.Xi066 θ X := by
  rw [KWPole066.Xi066_eq_finite066]
  funext i
  simp [Xi084]

theorem P084_one084 (F : SpatialPoint → Fin 24 → ℂ) : P084 1 F = KWProjection082.P082 F := by
  funext z
  simp only [P084, KWProjection082.P082]
  congr 1
  exact intervalIntegral.integral_congr (fun θ _ => xi084_one084 (-θ) _)

/-- **Exact positive compatibility.**  An equality of `Pair084`, both components. -/
theorem pairProj_one084 (p : Pair084) : pairProj084 1 p = KWOpposite083.plusPair083 p := by
  simp only [pairProj084, KWOpposite083.plusPair083, KWProjection082.projectedR082,
    KWProjection082.projectedI082, P084_one084]

/-! ## 2. The conjugation continuous-linear map on the 24-slot fibre. -/

/-- Slotwise complex conjugation as a REAL continuous-linear map, so that it may be
moved through the Bochner interval integral. -/
noncomputable def C084 : (Fin 24 → ℂ) →L[ℝ] (Fin 24 → ℂ) :=
  ContinuousLinearMap.pi
    (fun i => (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) i))

theorem C084_apply084 (X : Fin 24 → ℂ) : C084 X = KWOpposite083.C083 X := by
  funext i
  simp [C084, KWOpposite083.C083, ContinuousLinearMap.proj]

/-! ## 3. The 081 unpacking under conjugation. -/

theorem sliceR_conj084 (G : SpatialPoint → Fin 24 → ℂ) :
    KWProjectionConsumer081.sliceR081 (fun z => KWOpposite083.C083 (G z))
      = KWProjectionConsumer081.sliceR081 G := by
  refine Prod.ext (funext fun z => funext fun i => funext fun k => ?_)
    (funext fun z => funext fun i => funext fun k => ?_)
  · show (star (G z (slotIdx070 (0, i, k)))).re = (G z (slotIdx070 (0, i, k))).re
    simp
  · show (star (G z (slotIdx070 (1, i, k)))).re = (G z (slotIdx070 (1, i, k))).re
    simp

theorem sliceI_conj084 (G : SpatialPoint → Fin 24 → ℂ) :
    KWProjectionConsumer081.sliceI081 (fun z => KWOpposite083.C083 (G z))
      = -(KWProjectionConsumer081.sliceI081 G) := by
  refine Prod.ext (funext fun z => funext fun i => funext fun k => ?_)
    (funext fun z => funext fun i => funext fun k => ?_)
  · show (star (G z (slotIdx070 (0, i, k)))).im = -((G z (slotIdx070 (0, i, k))).im)
    simp
  · show (star (G z (slotIdx070 (1, i, k)))).im = -((G z (slotIdx070 (1, i, k))).im)
    simp

/-! ## 4. `Xi084 (-1)` IS the accepted opposite action, and conjugation transport. -/

theorem xi084_negOne084 (θ : ℝ) (X : Fin 24 → ℂ) :
    Xi084 (-1) θ X = KWOpposite083.XiMinus083 θ X := by
  funext i
  simp [Xi084, KWOpposite083.XiMinus083]

theorem xi066_conj084 (θ : ℝ) (X : Fin 24 → ℂ) :
    KWPole066.Xi066 θ (KWOpposite083.C083 X) = C084 (Xi084 (-1) θ X) := by
  rw [C084_apply084, xi084_negOne084]
  exact KWConjAction083.Xi066_C083_083 θ X

/-- **The honest conjugation through the integral.**  `hint` is the winding `-1`
orbit integrability supplied by lane B. -/
theorem P082_conj084 (F : SpatialPoint → Fin 24 → ℂ) (z : SpatialPoint)
    (hint : IntervalIntegrable (fun θ : ℝ => Xi084 (-1) (-θ) (F (KWActual070.rot070 θ z)))
      MeasureTheory.volume 0 (2 * Real.pi)) :
    KWProjection082.P082 (fun w => KWOpposite083.C083 (F w)) z
      = KWOpposite083.C083 (P084 (-1) F z) := by
  have hcong : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        KWPole066.Xi066 (-θ) (KWOpposite083.C083 (F (KWActual070.rot070 θ z))))
      = ∫ θ in (0 : ℝ)..(2 * Real.pi),
        C084 (Xi084 (-1) (-θ) (F (KWActual070.rot070 θ z))) :=
    intervalIntegral.integral_congr (fun θ _ => xi066_conj084 (-θ) _)
  have hcomm : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        C084 (Xi084 (-1) (-θ) (F (KWActual070.rot070 θ z))))
      = C084 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Xi084 (-1) (-θ) (F (KWActual070.rot070 θ z))) :=
    C084.intervalIntegral_comp_comm hint
  simp only [KWProjection082.P082, P084]
  rw [hcong, hcomm, ← C084_apply084, map_smul]

/-- **Exact negative compatibility.**  An equality of `Pair084`, both components,
obtained by conjugation through the integral and the unpacking. -/
theorem pairProj_negOne084 (p : Pair084)
    (hint : ∀ z : SpatialPoint, IntervalIntegrable
      (fun θ : ℝ => Xi084 (-1) (-θ)
        (KWActual070.complexAt070 p.1 p.2 (KWActual070.rot070 θ z)))
      MeasureTheory.volume 0 (2 * Real.pi)) :
    pairProj084 (-1) p = KWOpposite083.minusPair083 p := by
  set F : SpatialPoint → Fin 24 → ℂ := KWActual070.complexAt070 p.1 p.2 with hF
  have hG : KWActual070.complexAt070 (KWOpposite083.tau083 p).1 (KWOpposite083.tau083 p).2
      = fun z => KWOpposite083.C083 (F z) :=
    funext (fun z => KWConjAction083.complexAt_tau083 p z)
  have hP : KWProjection082.P082
      (KWActual070.complexAt070 (KWOpposite083.tau083 p).1 (KWOpposite083.tau083 p).2)
      = fun z => KWOpposite083.C083 (P084 (-1) F z) := by
    rw [hG]
    exact funext (fun z => P082_conj084 F z (hint z))
  have h1 : (KWOpposite083.minusPair083 p).1
      = KWProjectionConsumer081.sliceR081 (P084 (-1) F) := by
    show KWProjection082.projectedR082 (KWOpposite083.tau083 p).1 (KWOpposite083.tau083 p).2
        = KWProjectionConsumer081.sliceR081 (P084 (-1) F)
    rw [KWProjection082.projectedR082, hP, sliceR_conj084]
  have h2 : (KWOpposite083.minusPair083 p).2
      = KWProjectionConsumer081.sliceI081 (P084 (-1) F) := by
    show -(KWProjection082.projectedI082 (KWOpposite083.tau083 p).1
        (KWOpposite083.tau083 p).2) = KWProjectionConsumer081.sliceI081 (P084 (-1) F)
    rw [KWProjection082.projectedI082, hP, sliceI_conj084, neg_neg]
  exact Prod.ext h1.symm h2.symm

end KWConsumer084

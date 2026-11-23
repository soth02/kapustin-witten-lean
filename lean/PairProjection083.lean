/-
Packet 083, lane C.

`Pair083`-level algebra of the accepted packet-082 projection `KWOpposite083.plusPair083`.

Both results are equalities of `KWOpposite083.Pair083 = SliceCorrection × SliceCorrection`,
not equalities of the complex field `KWProjection082.P082`.  The 082 function-level facts
`KWAverage082.complex_linear082` and `KWAverage082.idempotent082` are used as suppliers and
are NOT re-proved; every use of `complex_linear082` supplies its two continuity hypotheses
from the `PairCore083` hypotheses through `KWProjectionConsumer082.continuous_complexAt082`,
so no integral additivity is claimed on a non-integrable field.

The two interfaces that do the real work here are:
  * `complexAt_linear083` -- the real-linear transport of the complexified 24-slot trace
    `KWActual070.complexAt070` through the pair operations, proved from
    `KWAngularCoreLinear.sliceCoefficient_{add,smul}`;
  * `sliceR_linear083` / `sliceI_linear083` -- real linearity of the 081 unpacking maps
    `KWProjectionConsumer081.slice{R,I}081`, which is what turns a `P082` function identity
    back into a `SliceCorrection` identity.

No `sorry`, no custom axiom.
-/
import OppositeData083
import ProjectionConsumer082
import ProjectionAverage082

set_option autoImplicit false

noncomputable section
set_option maxHeartbeats 1600000

namespace KWPairProj083

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070
open scoped ContDiff

/-! ## 1. Real-linear transport of the complexified trace.

This is the risky interface: the INPUT of the projection has to transport through the
real-linear pair operations before `KWAverage082.complex_linear082` can be applied. -/

/-- **Real-linear transport of the complexified 24-slot trace.**  Nothing about the
projection enters; this is the literal slot algebra of `complexAt070`. -/
theorem complexAt_linear083 (c : ℝ) (vR vI wR wI : SliceCorrection) (z : SpatialPoint) :
    complexAt070 (c • vR + wR) (c • vI + wI) z
      = ((c : ℂ)) • complexAt070 vR vI z + complexAt070 wR wI z := by
  funext j
  simp only [complexAt070, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    KWAngularCoreLinear.sliceCoefficient_add, KWAngularCoreLinear.sliceCoefficient_smul,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-! ## 2. Real linearity of the two 081 unpacking maps. -/

/-- The real-part unpacking `sliceR081` is REAL-linear in the 24-slot complex field. -/
theorem sliceR_linear083 (c : ℝ) (F G : SpatialPoint → Fin 24 → ℂ) :
    KWProjectionConsumer081.sliceR081 (fun z => ((c : ℂ)) • F z + G z)
      = c • KWProjectionConsumer081.sliceR081 F + KWProjectionConsumer081.sliceR081 G := by
  refine Prod.ext (funext fun z => funext fun i => funext fun k => ?_)
    (funext fun z => funext fun i => funext fun k => ?_)
  · show (((c : ℂ)) • F z (slotIdx070 (0, i, k)) + G z (slotIdx070 (0, i, k))).re
        = c • (F z (slotIdx070 (0, i, k))).re + (G z (slotIdx070 (0, i, k))).re
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  · show (((c : ℂ)) • F z (slotIdx070 (1, i, k)) + G z (slotIdx070 (1, i, k))).re
        = c • (F z (slotIdx070 (1, i, k))).re + (G z (slotIdx070 (1, i, k))).re
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring

/-- The imaginary-part unpacking `sliceI081` is REAL-linear in the 24-slot complex field. -/
theorem sliceI_linear083 (c : ℝ) (F G : SpatialPoint → Fin 24 → ℂ) :
    KWProjectionConsumer081.sliceI081 (fun z => ((c : ℂ)) • F z + G z)
      = c • KWProjectionConsumer081.sliceI081 F + KWProjectionConsumer081.sliceI081 G := by
  refine Prod.ext (funext fun z => funext fun i => funext fun k => ?_)
    (funext fun z => funext fun i => funext fun k => ?_)
  · show (((c : ℂ)) • F z (slotIdx070 (0, i, k)) + G z (slotIdx070 (0, i, k))).im
        = c • (F z (slotIdx070 (0, i, k))).im + (G z (slotIdx070 (0, i, k))).im
    simp only [smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  · show (((c : ℂ)) • F z (slotIdx070 (1, i, k)) + G z (slotIdx070 (1, i, k))).im
        = c • (F z (slotIdx070 (1, i, k))).im + (G z (slotIdx070 (1, i, k))).im
    simp only [smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring

/-! ## 3. The two pair-level targets. -/

/-- **Target 1: real linearity of the projection at the `Pair083` level.** -/
theorem plusPair_linear083 (c : ℝ) (p q : KWOpposite083.Pair083)
    (hp : KWOpposite083.PairCore083 p) (hq : KWOpposite083.PairCore083 q) :
    KWOpposite083.plusPair083 (c • p + q)
      = c • KWOpposite083.plusPair083 p + KWOpposite083.plusPair083 q := by
  have hF : Continuous (complexAt070 p.1 p.2) :=
    KWProjectionConsumer082.continuous_complexAt082 p.1 p.2 hp.1 hp.2
  have hG : Continuous (complexAt070 q.1 q.2) :=
    KWProjectionConsumer082.continuous_complexAt082 q.1 q.2 hq.1 hq.2
  have hin : complexAt070 (c • p.1 + q.1) (c • p.2 + q.2)
      = fun z => ((c : ℂ)) • complexAt070 p.1 p.2 z + complexAt070 q.1 q.2 z := by
    funext z
    exact complexAt_linear083 c p.1 p.2 q.1 q.2 z
  have hP : KWProjection082.P082 (complexAt070 (c • p.1 + q.1) (c • p.2 + q.2))
      = fun z => ((c : ℂ)) • KWProjection082.P082 (complexAt070 p.1 p.2) z
          + KWProjection082.P082 (complexAt070 q.1 q.2) z := by
    rw [hin]
    funext z
    exact KWAverage082.complex_linear082 ((c : ℂ)) (complexAt070 p.1 p.2)
      (complexAt070 q.1 q.2) hF hG z
  have h1 : KWProjection082.projectedR082 (c • p.1 + q.1) (c • p.2 + q.2)
      = c • KWProjection082.projectedR082 p.1 p.2
        + KWProjection082.projectedR082 q.1 q.2 := by
    show KWProjectionConsumer081.sliceR081
        (KWProjection082.P082 (complexAt070 (c • p.1 + q.1) (c • p.2 + q.2)))
      = c • KWProjectionConsumer081.sliceR081 (KWProjection082.P082 (complexAt070 p.1 p.2))
        + KWProjectionConsumer081.sliceR081 (KWProjection082.P082 (complexAt070 q.1 q.2))
    rw [hP]
    exact sliceR_linear083 c (KWProjection082.P082 (complexAt070 p.1 p.2))
      (KWProjection082.P082 (complexAt070 q.1 q.2))
  have h2 : KWProjection082.projectedI082 (c • p.1 + q.1) (c • p.2 + q.2)
      = c • KWProjection082.projectedI082 p.1 p.2
        + KWProjection082.projectedI082 q.1 q.2 := by
    show KWProjectionConsumer081.sliceI081
        (KWProjection082.P082 (complexAt070 (c • p.1 + q.1) (c • p.2 + q.2)))
      = c • KWProjectionConsumer081.sliceI081 (KWProjection082.P082 (complexAt070 p.1 p.2))
        + KWProjectionConsumer081.sliceI081 (KWProjection082.P082 (complexAt070 q.1 q.2))
    rw [hP]
    exact sliceI_linear083 c (KWProjection082.P082 (complexAt070 p.1 p.2))
      (KWProjection082.P082 (complexAt070 q.1 q.2))
  have hL : KWOpposite083.plusPair083 (c • p + q)
      = (KWProjection082.projectedR082 (c • p.1 + q.1) (c • p.2 + q.2),
         KWProjection082.projectedI082 (c • p.1 + q.1) (c • p.2 + q.2)) := rfl
  have hR : c • KWOpposite083.plusPair083 p + KWOpposite083.plusPair083 q
      = (c • KWProjection082.projectedR082 p.1 p.2 + KWProjection082.projectedR082 q.1 q.2,
         c • KWProjection082.projectedI082 p.1 p.2
           + KWProjection082.projectedI082 q.1 q.2) := rfl
  rw [hL, hR, h1, h2]

/-- **Target 2: idempotence of the projection at the `Pair083` level.** -/
theorem plusPair_idempotent083 (p : KWOpposite083.Pair083)
    (hp : KWOpposite083.PairCore083 p) :
    KWOpposite083.plusPair083 (KWOpposite083.plusPair083 p) = KWOpposite083.plusPair083 p := by
  have hF : Continuous (complexAt070 p.1 p.2) :=
    KWProjectionConsumer082.continuous_complexAt082 p.1 p.2 hp.1 hp.2
  have hin : complexAt070 (KWProjection082.projectedR082 p.1 p.2)
        (KWProjection082.projectedI082 p.1 p.2)
      = KWProjection082.P082 (complexAt070 p.1 p.2) := by
    funext z
    exact KWProjectionConsumer082.complexAt_projected082 p.1 p.2 z
  have hP : KWProjection082.P082 (complexAt070 (KWProjection082.projectedR082 p.1 p.2)
        (KWProjection082.projectedI082 p.1 p.2))
      = KWProjection082.P082 (complexAt070 p.1 p.2) := by
    rw [hin]
    exact KWAverage082.idempotent082 (complexAt070 p.1 p.2) hF
  have h1 : KWProjection082.projectedR082 (KWProjection082.projectedR082 p.1 p.2)
        (KWProjection082.projectedI082 p.1 p.2)
      = KWProjection082.projectedR082 p.1 p.2 := by
    show KWProjectionConsumer081.sliceR081 (KWProjection082.P082
        (complexAt070 (KWProjection082.projectedR082 p.1 p.2)
          (KWProjection082.projectedI082 p.1 p.2)))
      = KWProjectionConsumer081.sliceR081 (KWProjection082.P082 (complexAt070 p.1 p.2))
    rw [hP]
  have h2 : KWProjection082.projectedI082 (KWProjection082.projectedR082 p.1 p.2)
        (KWProjection082.projectedI082 p.1 p.2)
      = KWProjection082.projectedI082 p.1 p.2 := by
    show KWProjectionConsumer081.sliceI081 (KWProjection082.P082
        (complexAt070 (KWProjection082.projectedR082 p.1 p.2)
          (KWProjection082.projectedI082 p.1 p.2)))
      = KWProjectionConsumer081.sliceI081 (KWProjection082.P082 (complexAt070 p.1 p.2))
    rw [hP]
  have hL : KWOpposite083.plusPair083 (KWOpposite083.plusPair083 p)
      = (KWProjection082.projectedR082 (KWProjection082.projectedR082 p.1 p.2)
           (KWProjection082.projectedI082 p.1 p.2),
         KWProjection082.projectedI082 (KWProjection082.projectedR082 p.1 p.2)
           (KWProjection082.projectedI082 p.1 p.2)) := rfl
  have hR : KWOpposite083.plusPair083 p
      = (KWProjection082.projectedR082 p.1 p.2,
         KWProjection082.projectedI082 p.1 p.2) := rfl
  rw [hL, hR, h1, h2]

end KWPairProj083

#print axioms KWPairProj083.plusPair_linear083
#print axioms KWPairProj083.plusPair_idempotent083

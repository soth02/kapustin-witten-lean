import KerRealNestedOperatorCompletion880
import Preparation858
import SpatialDerivatives858
import FirstOrderSquare858
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWRegularityImports KWE3HExt146 KWTargetApproximation KWStaticKWAlgebra
open scoped ContDiff
namespace KerRealCovariantSquareCompletion882

/-- Convert normalized output rows back to the SAME ordered (a0..a3,b0..b3) slots. -/
noncomputable def outputAsField (o : KWA3OutputL2.OutputValue) : FieldValue :=
  (WithLp.equiv 2 _).symm (fun c =>
    o (⟨4*c.1.val+c.2.1.val, by omega⟩,c.2.2))

noncomputable def literalH (d : Data) (f : Field) : Field :=
  fun z => outputAsField (Hpt d (decode f) z)

/-- Ordinary spatial derivative plus the original reconstructed connection bracket. -/
noncomputable def covD (d : Data) (j : Fin 3) (f : Field) : Field :=
  fun z => (WithLp.equiv 2 _).symm (fun c =>
    spatialCoordDeriv (fun q => f q c) z j +
      bracket ((staticBackground d).1 (KWA3StaticSlices.insertTime 0 z) j.succ)
        (fun k => f z (c.1,(c.2.1,k))) c.2.2)

noncomputable def phiAct (d : Data) (i : Fin 3) (f : Field) : Field :=
  fun z => (WithLp.equiv 2 _).symm (fun c =>
    bracket ((staticBackground d).2 (KWA3StaticSlices.insertTime 0 z) i.castSucc)
      (fun k => f z (c.1,(c.2.1,k))) c.2.2)


end KerRealCovariantSquareCompletion882

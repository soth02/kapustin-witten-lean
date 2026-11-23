import KerRealJoinObjects796
import KerRealA1SmoothPotential846
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWRegularityImports KWE3HExt146 KWTargetApproximation KWStaticKWAlgebra
open KWStaticKWReconstruction KWOperatorConjugation KWPrincipalSymbol
open scoped ContDiff
namespace KerRealFirstOrderDictionary870

abbrev RV := Fin 8 → Vec

noncomputable def outputAsField (o : KWA3OutputL2.OutputValue) : FieldValue :=
  (WithLp.equiv 2 _).symm (fun c =>
    o (⟨4*c.1.val+c.2.1.val, by omega⟩,c.2.2))

noncomputable def literalH (d : Data) (f : KWJoinObjects796.Field) : KWJoinObjects796.Field :=
  fun z => outputAsField (Hpt d (decode f) z)

noncomputable def rowsOf (v : FieldValue) : RV :=
  fun r k => if h : r.val < 4 then
    v (0,(⟨r.val, h⟩,k))
  else
    v (1,(⟨r.val - 4, by omega⟩,k))

noncomputable def pot (A P : Fields) (v : RV) : RV :=
  KWA3StaticTimeSplit.normalize (orderedRows A P
    (fun i => v ⟨i.val, by omega⟩)
    (fun i => v ⟨4+i.val, by omega⟩) 0 0)

noncomputable def principal (j : Fin 3) (v : RV) : RV :=
  KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
    (fun axis i => if axis = j.succ then v ⟨i.val, by omega⟩ else 0)
    (fun axis i => if axis = j.succ then v ⟨4+i.val, by omega⟩ else 0))

noncomputable def connectionAt (d : Data) (z : SpatialPoint) : Fields :=
  (KWTargetApproximation.staticBackground d).1 (insertTime 0 z)

noncomputable def higgsAt (d : Data) (z : SpatialPoint) : Fields :=
  (KWTargetApproximation.staticBackground d).2 (insertTime 0 z)

noncomputable def rowD (v : SpatialPoint → RV) (j : Fin 3) (z : SpatialPoint) : RV :=
  fun r k => spatialCoordDeriv (fun q => v q r k) z j

noncomputable def coeffD (a : SpatialPoint → Fields) (j : Fin 3)
    (z : SpatialPoint) : Fields :=
  fun i k => spatialCoordDeriv (fun q => a q i k) z j



-- The last selector is checked before any row algebra.
theorem row7_colour2_selector (f : KWJoinObjects796.Field) :
    (fun q => rowsOf (f q) 7 2) = (fun q => f q (1,(3,2))) := rfl

theorem output_rows (o : KWA3OutputL2.OutputValue) :
    rowsOf (outputAsField o) = fun r k => o (r,k) := by
  funext r k
  fin_cases r <;> rfl

theorem literal_rows (d : Data) (f : KWJoinObjects796.Field) (z : SpatialPoint) :
    rowsOf (literalH d f z) =
      KWA3StaticTimeSplit.normalize (orderedRows (connectionAt d z) (higgsAt d z)
        ((decode f).1 z) ((decode f).2 z)
        (sliceJets (decode f).1 z) (sliceJets (decode f).2 z)) := by
  unfold literalH
  rw [output_rows]
  rfl

noncomputable def spatialJets (w : Fin 3 → RV) (b : Fin 2) : Jets :=
  fun axis => Fin.cases (fun _ _ => 0)
    (fun j i k => w j ⟨4*b.val+i.val, by omega⟩ k) axis

theorem decoded_values (f : KWJoinObjects796.Field) (z : SpatialPoint) :
    ((decode f).1 z, (decode f).2 z) =
      ((fun i => rowsOf (f z) ⟨i.val, by omega⟩),
       (fun i => rowsOf (f z) ⟨4+i.val, by omega⟩)) := by
  apply Prod.ext <;> funext i k <;> fin_cases i <;> rfl

theorem decoded_jets (f : KWJoinObjects796.Field) (z : SpatialPoint) (b : Fin 2) :
    sliceJets (if b = 0 then (decode f).1 else (decode f).2) z =
      spatialJets (fun j => rowD (fun q => rowsOf (f q)) j z) b := by
  funext axis i k
  fin_cases b <;> fin_cases axis <;> fin_cases i <;> rfl


end KerRealFirstOrderDictionary870

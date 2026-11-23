import KerRealStep5RowA1SmoothRepRegularize789

set_option autoImplicit false
noncomputable section
namespace KerRealStep5RowA1LiteralSystemSmoothValue792
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open KWSequential713 KWE3JetCarrier121 KWRegularityImports KWA3OutputL2
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol
open KWA3StaticTimeSplit KWE3JetRows168 KWE3BoundOnRows176 KWE3HExt146
open KerRealStep5RowA1SmoothRepRegularize789
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

@[simp] theorem bracket_zero_left (v : Vec) : bracket 0 v = 0 := by
  ext k; fin_cases k <;> simp [bracket]
@[simp] theorem bracket_zero_right (v : Vec) : bracket v 0 = 0 := by
  ext k; fin_cases k <;> simp [bracket]

/-- One spatial derivative, with the time row zero. -/
noncomputable def axisJet (j : Fin 3) (s : Fin 2) (u : FieldValue) : Jets :=
  fun axis i k => if axis = j.succ then u (s,i,k) else 0

noncomputable def A (j : Fin 3) : FieldValue →L[ℝ] OutputValue :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => pack (Krow (axisJet j 0 u) (axisJet j 1 u))
      map_add' := by
        intro u v
        have h : ∀ s, axisJet j s (u+v) = axisJet j s u + axisJet j s v := by
          intro s; ext axis i k; by_cases haxis : axis = j.succ <;> simp [axisJet, haxis]
        simp only [h, Krow_add, pack_add]
      map_smul' := by
        intro c u
        have h : ∀ s, axisJet j s (c • u) = c • axisJet j s u := by
          intro s; ext axis i k; by_cases haxis : axis = j.succ <;> simp [axisJet, haxis]
        simp only [h, Krow_smul, pack_smul, RingHom.id_apply] }

/-- The literal background potential, on actual field values. -/
noncomputable def V (d : KWTargetApproximation.Data) (z : SpatialPoint) :
    FieldValue →L[ℝ] OutputValue :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => pack (Vrow d z (fun i k => u (0,i,k)) (fun i k => u (1,i,k)))
      map_add' := by
        intro u v
        exact (congrArg pack (Vrow_add d z _ _ _ _)).trans (pack_add _ _)
      map_smul' := by
        intro c u
        exact (congrArg pack (Vrow_smul d z c _ _)).trans (pack_smul _ _) }

theorem A_apply (j : Fin 3) (u : FieldValue) :
    A j u = pack (Krow (axisJet j 0 u) (axisJet j 1 u)) := rfl

theorem V_apply (d : KWTargetApproximation.Data) (z : SpatialPoint) (u : FieldValue) :
    V d z u = pack (Vrow d z (fun i k => u (0,i,k)) (fun i k => u (1,i,k))) := rfl


end KerRealStep5RowA1LiteralSystemSmoothValue792

import ProjectionFibre776

set_option autoImplicit false
noncomputable section
namespace KerRealProjectionClosure776
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open KWE3JetCarrier121 KWRegularityImports MeasureTheory Set Filter
open KerRealProjectionFibre776
open scoped ContDiff ENNReal Topology

noncomputable def liftLp (P : FieldValue →L[ℝ] FieldValue) : SliceJetL2 →L[ℝ] SliceJetL2 :=
  (blockMap P).compLpL 2 spatialMeasure

theorem liftLp_core (P : FieldValue →L[ℝ] FieldValue)
    (v : SliceCorrection) (hv : SliceCore v) :
    liftLp P (sliceRepresentative v hv) =
      sliceRepresentative (decode (fun z => P (value v z))) (core_map P v hv) := by
  apply Lp.ext
  filter_upwards [(blockMap P).coeFn_compLpL (p := 2) (μ := spatialMeasure)
      (sliceRepresentative v hv), sliceRepresentative_represents v hv,
    sliceRepresentative_represents _ (core_map P v hv)] with z h1 h2 h3
  change (liftLp P (sliceRepresentative v hv)) z =
    blockMap P ((sliceRepresentative v hv) z) at h1
  rw [h1, h2, h3, jet_map P v hv]

theorem liftLp_mem (P : FieldValue →L[ℝ] FieldValue) (X : E3) :
    liftLp P (X : SliceJetL2) ∈ E3 := by
  apply map_mem_closure (liftLp P).continuous X.2
  rintro Y ⟨v, hv, rfl⟩
  exact ⟨decode (fun z => P (value v z)), core_map P v hv, (liftLp_core P v hv).symm⟩

noncomputable def extension (P : FieldValue →L[ℝ] FieldValue) : E3 →L[ℝ] E3 :=
  ((liftLp P).comp E3.subtypeL).codRestrict E3 (liftLp_mem P)

theorem extension_core (P : FieldValue →L[ℝ] FieldValue)
    (v : SliceCorrection) (hv : SliceCore v) :
    extension P (coreElement v hv) =
      coreElement (decode (fun z => P (value v z))) (core_map P v hv) := by
  apply Subtype.ext
  exact liftLp_core P v hv

theorem extension_realize (P : FieldValue →L[ℝ] FieldValue) (X : E3) :
    realize (extension P X) =ᵐ[spatialMeasure] fun z => P (realize X z) := by
  have ha := hardyProj.coeFn_compLpL (p := 2) (μ := spatialMeasure)
    (liftLp P (X : SliceJetL2))
  have hb := (blockMap P).coeFn_compLpL (p := 2) (μ := spatialMeasure) (X : SliceJetL2)
  have hc := hardyProj.coeFn_compLpL (p := 2) (μ := spatialMeasure) (X : SliceJetL2)
  filter_upwards [ha, hb, hc] with z h1 h2 h3
  change (liftLp P (X : SliceJetL2)) z = blockMap P ((X : SliceJetL2) z) at h2
  change z 2 • hardyPart (liftLp P (X : SliceJetL2)) z =
    P (z 2 • hardyPart (X : SliceJetL2) z)
  unfold hardyPart
  rw [h1, h2, h3, map_smul]
  congr 1

theorem extension_id_core (v : SliceCorrection) (hv : SliceCore v) :
    extension (ContinuousLinearMap.id ℝ FieldValue) (coreElement v hv) = coreElement v hv := by
  have h := extension_core (ContinuousLinearMap.id ℝ FieldValue) v hv
  simpa only [ContinuousLinearMap.id_apply, decode_value] using h

end KerRealProjectionClosure776

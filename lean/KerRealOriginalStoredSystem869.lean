import KerRealA1JetPrincipalSplit846
import Typed161

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace KerRealOriginalStoredSystem869

open KWE3HExt146 KWE3JetCarrier121 KWA3SliceCore KWA3SliceMeasure
open KWA3StaticSlices KWCSliceJets KWE3BoundOnRows176 MeasureTheory

set_option synthInstance.maxHeartbeats 80000 in
/-- Agreement for the defined operator, not an existential extension witness. -/
theorem Hact_core_agree
    (d : KWTargetApproximation.Data) (C : ℝ)
    (hB : BoundOn (Hpt d) C) (v : SliceCorrection) (hv : SliceCore v) :
    (fun z => KWCoreLowerBoundTyped161.Hact d C hB (coreElement v hv) z)
      =ᵐ[spatialMeasure] Hpt d v := by
  let ha := fun v w (hv : SliceCore v) (hw : SliceCore w) => Hpt_add d hv hw
  let hb := fun (c : ℝ) v (_ : SliceCore v) => Hpt_smul d c v
  have e : HE3 ha hb hB (coreElement v hv) = lift hB v hv := by
    have he := ContinuousLinearMap.extend_eq (gC ha hb hB) S.subtypeL S_dense S_unif
      ⟨coreElement v hv, coreElement_mem_S v hv⟩
    rw [HE3, show coreElement v hv = S.subtypeL ⟨coreElement v hv, coreElement_mem_S v hv⟩
      from rfl, he]
    exact g_eq ha hb hB _ v hv rfl
  change (fun z => HE3 ha hb hB (coreElement v hv) z) =ᵐ[spatialMeasure] Hpt d v
  rw [e]
  exact lift_ae hB v hv

/-- The full stored system is the representative of the named Hact output. -/
theorem Hact_stored_system
    (d : KWTargetApproximation.Data) (C : ℝ)
    (hB : BoundOn (Hpt d) C) (X : E3) :
    (fun z => KWCoreLowerBoundTyped161.Hact d C hB X z) =ᵐ[spatialMeasure]
      (fun z => (∑ j : Fin 3, KerRealStep5RowA1LiteralSystemSmoothValue792.A j
        (KerRealStep5RowA1SmoothRepRegularize789.derivProj j
          ((X : SliceJetL2) z))) +
        KerRealStep5RowA1LiteralSystemSmoothValue792.V d z (realize X z)) := by
  have hr := E3_rowMap d (KWCoreLowerBoundTyped161.Hact d C hB)
    (Hact_core_agree d C hB) X
  filter_upwards [hr, fldOf_realize X 0, fldOf_realize X 1] with z hz h0 h1
  have hv : (WithLp.equiv 2 (KWRegularityImports.Slot → ℝ)).symm
      (fun c => z 2 * (X : SliceJetL2) z (0,c)) = realize X z := by
    ext c
    rcases c with ⟨s, i, k⟩
    fin_cases s
    · exact h0 i k
    · exact h1 i k
  rw [hz, KerRealA1JetPrincipalSplit846.rowMap_principal_potential, hv]

theorem stored_system_of_Hact_zero
    (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (C : ℝ)
    (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C)
    (X : KWE3JetCarrier121.E3)
    (hnull : KWCoreLowerBoundTyped161.Hact d C hB X = 0) :
    ∀ᵐ z ∂KWA3SliceMeasure.spatialMeasure,
      (∑ j : Fin 3, KerRealStep5RowA1LiteralSystemSmoothValue792.A j
        (KerRealStep5RowA1SmoothRepRegularize789.derivProj j
          ((X : KWCSliceJets.SliceJetL2) z))) +
      KerRealStep5RowA1LiteralSystemSmoothValue792.V d z
        (KWE3JetCarrier121.realize X z) = 0 := by
  have hn := (Lp.eq_zero_iff_ae_eq_zero (f := KWCoreLowerBoundTyped161.Hact d C hB X)).mp hnull
  filter_upwards [Hact_stored_system d C hB X, hn] with z hz hnz
  exact hz.symm.trans hnz

/-- Reverse check: no output coordinate was discarded. -/
theorem Hact_zero_of_stored_system
    (d : KWTargetApproximation.Data) (C : ℝ)
    (hB : BoundOn (Hpt d) C) (X : E3)
    (hsys : ∀ᵐ z ∂spatialMeasure,
      (∑ j : Fin 3, KerRealStep5RowA1LiteralSystemSmoothValue792.A j
        (KerRealStep5RowA1SmoothRepRegularize789.derivProj j ((X : SliceJetL2) z))) +
      KerRealStep5RowA1LiteralSystemSmoothValue792.V d z (realize X z) = 0) :
    KWCoreLowerBoundTyped161.Hact d C hB X = 0 := by
  apply (Lp.eq_zero_iff_ae_eq_zero (f := KWCoreLowerBoundTyped161.Hact d C hB X)).mpr
  filter_upwards [Hact_stored_system d C hB X, hsys] with z hz hsz
  exact hz.trans hsz

end KerRealOriginalStoredSystem869

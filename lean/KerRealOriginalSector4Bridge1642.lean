import KerRealOriginalE3EvenTwo905
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealOriginalSector4Bridge1642
open KWJoinObjects796 KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open KerRealProjectionAlgebra800
open scoped ContDiff ENNReal Topology RealInnerProductSpace

theorem sector4_guards1642
    (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d)
    (C : Real)
    (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C)
    (X : KWE3JetCarrier121.E3)
    (hnull : KWCoreLowerBoundTyped161.Hact d C hB X = 0) :
    ∃ f : KWJoinObjects796.Field,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) f KWA3SliceCore.spatialH ∧
      f =ᵐ[KWA3SliceMeasure.spatialMeasure] KWE3JetCarrier121.realize X ∧
      Integrable (fun z => KWA3SliceEnergy.spatialDensity
        (KWSequential713.decode (KWJoinObjects796.proj 4 f)) z)
        KWA3SliceMeasure.spatialMeasure ∧
      (∀ z ∈ KWA3SliceCore.spatialH,
        KWE3HExt146.Hpt d (KWSequential713.decode (KWJoinObjects796.proj 4 f)) z = 0) := by
  have hr := KerRealA1Completion875.smoothRepresentative_of_interiorRegularity hReg
  obtain ⟨v, hv, he, _hj, _hi, _hn, hH⟩ := hr d hd hs C hB X hnull
  have hf := KerRealTypeIIKernelLifts897.value_smoothOn v hv
  have hI := KerRealOriginalE3TypeIZero896.typeI_zero796 hr
    KerRealSeamA1A4743.cutoffEnergy d hd hs C hB X hnull
  have hIa : proj 0 (value v) =ᵐ[spatialMeasure] 0 := by
    filter_upwards [he, hI] with z hez hIz
    exact (congrArg (projValue 0) hez).trans hIz
  have hIp : ∀ z ∈ spatialH, proj 0 (value v) z = 0 :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq (μ := volume) hIa openH
      ((projCLM 0).contDiff.comp_contDiffOn hf).continuousOn continuousOn_const
  have hsplit := KerRealTypeIINormSplit804.typeII_norm_split796 d (value v) hf hIp
  have hproj : ∀ z ∈ spatialH, Hpt d (decode (proj 4 (value v))) z = 0 := by
    intro z hz
    have hz0 : hnorm d (value v) z = 0 := by
      simp [hnorm, KerRealProjectionFibre776.decode_value, hH z hz]
    have ha := hsplit z hz
    have hn : ∀ t : Fin 5, 0 ≤ hnorm d (proj t (value v)) z := fun t => sq_nonneg _
    have heq : hnorm d (proj 4 (value v)) z = 0 := by
      linarith [hn 1, hn 2, hn 3, hn 4]
    apply norm_eq_zero.mp
    have hnn := norm_nonneg (Hpt d (decode (proj 4 (value v))) z)
    unfold hnorm at heq
    nlinarith
  obtain ⟨_hcore, PE, hPE, _hPEcore⟩ :=
    KerRealStep5RowA2Projection776.projection (projCLM 4)
  have hgs : ContDiffOn ℝ (∞ : WithTop ℕ∞) (proj 4 (value v)) spatialH :=
    (projCLM 4).contDiff.comp_contDiffOn hf
  have hge : proj 4 (value v) =ᵐ[spatialMeasure] realize (PE X) := by
    filter_upwards [he, hPE X] with z hez hpez
    exact (congrArg (projValue 4) hez).trans hpez.symm
  have hjg := KerRealStep5RowA1SmoothRepresentative784.jet_agreement_of_smooth_value
    (PE X) (proj 4 (value v)) hgs hge
  have hi := (KerRealSeamA1A4743.representative_energy_of_jet (PE X)
    (decode (proj 4 (value v))) hjg).1
  exact ⟨value v, hf, he, hi, hproj⟩
end KerRealOriginalSector4Bridge1642

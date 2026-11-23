import KerRealOddFourOriginal175
import KerRealSectorAssemblyStations174
import KerRealProjectedDensityIntegrable175
import KerRealEvenSixFieldZeroEnergy209

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealEvenSixOriginal209
open MeasureTheory
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation KWMinimumTarget KWE3JetCarrier121
open scoped ContDiff RealInnerProductSpace

theorem kre6_original209 :
    ∀ (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
      (hA : KWKerRealSourceBindCore717.IAngular)
      (hS : KerRealPositiveIntervalImports941.SourceISpecPositive941)
      (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
      (hs : KWMinimumTarget.ScalarData d) (C : ℝ)
      (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C) (X : KWE3JetCarrier121.E3),
      KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
        KWJoinObjects796.proj (2 : Fin 5) (KWE3JetCarrier121.realize X)
          =ᵐ[KWA3SliceMeasure.spatialMeasure] 0 := by
  intro hReg hA hS d hd hs C hB X hnull
  have hr := KerRealA1Completion875.smoothRepresentative_of_interiorRegularity hReg
  obtain ⟨v, hv, he, _hj, hEv, _hn, hH⟩ := hr d hd hs C hB X hnull
  have hf := KerRealTypeIIKernelLifts897.value_smoothOn v hv
  have hI := KerRealOriginalE3TypeIZero896.typeI_zero796 hr
    KerRealSeamA1A4743.cutoffEnergy d hd hs C hB X hnull
  have hIa : proj 0 (value v) =ᵐ[spatialMeasure] 0 := by
    filter_upwards [he, hI] with z hez hIz
    exact (congrArg (projValue 0) hez).trans hIz
  have hopen : IsOpen spatialH := isOpen_lt continuous_const (continuous_apply 2)
  have hcont : Continuous (projValue 0) := by
    unfold projValue
    induction sectorBasis 0 with
    | nil => simpa using (continuous_const : Continuous (fun _ : FieldValue => (0 : FieldValue)))
    | cons v vs ih =>
      simpa only [List.map_cons, List.sum_cons] using
        ((continuous_id.inner continuous_const).smul continuous_const).add ih
  have hIp : ∀ z ∈ spatialH, proj 0 (value v) z = 0 :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq (μ := volume) hIa hopen
      (hcont.comp_continuousOn hf.continuousOn) continuousOn_const
  have hsplit := KerRealTypeIINormSplit804.typeII_norm_split796 d (value v) hf hIp
  have hproj : ∀ z ∈ spatialH, Hpt d (decode (proj 2 (value v))) z = 0 := by
    intro z hz
    have hz0 : hnorm d (value v) z = 0 := by
      simp [hnorm, KerRealProjectionFibre776.decode_value, hH z hz]
    have ha := hsplit z hz
    have hn : ∀ t : Fin 5, 0 ≤ hnorm d (proj t (value v)) z := fun t => sq_nonneg _
    have heq : hnorm d (proj 2 (value v)) z = 0 := by
      linarith [hn 1, hn 2, hn 3, hn 4]
    apply norm_eq_zero.mp
    have hnn := norm_nonneg (Hpt d (decode (proj 2 (value v))) z)
    unfold hnorm at heq
    nlinarith
  have hE3 := KerRealProjectedDensity175.proj_density_integrable175 2 v hv hEv
  have hzero := KerRealEvenSixFieldZeroEnergy209.kre6_field_zero_energy209
    KerRealStep5RowA3BottomTrace776.bottomTrace
    KerRealStep5RowA3PrimitiveFubini776.primitiveFubini
    KerRealStep5RowA3ZeroVerticalConstant779.zeroVerticalConstant d hd hs (value v) hf hE3 hproj
  filter_upwards [he, hzero] with z hez hzz
  exact (congrArg (projValue 2) hez).symm.trans hzz

end KerRealEvenSixOriginal209

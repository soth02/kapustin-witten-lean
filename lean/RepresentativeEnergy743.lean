import AnalyticShapes713

/-! Consequences of agreement with the actual stored jet. This unit proves no
existence or regularity of a representative, and assumes no analytic A-row. -/
set_option autoImplicit false
noncomputable section
namespace KerRealSeamA1A4743
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWCSliceJets KWE3JetCarrier121 KWRegularityImports KWSequential713
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

/-- The energy clauses of A1 follow from actual stored-jet agreement alone. -/
theorem representative_energy_of_jet (X : E3) (v : SliceCorrection)
    (hj : (fun z => sliceEnergyJet v z) =ᵐ[spatialMeasure]
      (fun z => (X : SliceJetL2) z)) :
    Integrable (fun z => spatialDensity v z) spatialMeasure ∧
      (∫ z, spatialDensity v z ∂spatialMeasure) = ‖X‖^2 := by
  have he : (fun z => spatialDensity v z) =ᵐ[spatialMeasure]
      (fun z => ‖(X : SliceJetL2) z‖^2) := by
    filter_upwards [hj] with z hz
    rw [← sliceEnergyJet_norm_sq, hz]
  constructor
  · exact ((Lp.memLp (X : SliceJetL2)).norm.integrable_sq).congr he.symm
  · rw [integral_congr_ae he]
    change (∫ z, ‖(X : SliceJetL2) z‖^2 ∂spatialMeasure) = ‖(X : SliceJetL2)‖^2
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [] with z
    exact (real_inner_self_eq_norm_sq _).symm

/-- The field clause of A1 is already forced by the Hardy slots of the actual jet. -/
theorem representative_value_of_jet (X : E3) (v : SliceCorrection)
    (hj : (fun z => sliceEnergyJet v z) =ᵐ[spatialMeasure]
      (fun z => (X : SliceJetL2) z)) :
    value v =ᵐ[spatialMeasure] realize X := by
  have hH : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH :=
    ae_restrict_mem (measurableSet_lt measurable_const (measurable_pi_apply 2))
  have hp := hardyProj.coeFn_compLpL (p := 2) (μ := spatialMeasure) (X : SliceJetL2)
  filter_upwards [hH, hj, hp] with z hz hjet hproj
  have hy : z 2 ≠ 0 := ne_of_gt hz
  apply PiLp.ext
  intro i
  simp only [value, realize, hardyPart]
  rw [hproj, ← hjet]
  simp only [hardyProj, LinearMap.coe_toContinuousLinearMap', hardyProjLin,
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, WithLp.equiv_symm_pi_apply,
    sliceEnergyJet_hardy, smul_eq_mul]
  field_simp

/-- Every actual smooth compact core field is a consistency witness for the
jet-agreement premises; no jointly guarded background datum is asserted. -/
theorem representative_core_agreement (v : SliceCorrection) (hv : SliceCore v) :
    (fun z => sliceEnergyJet v z) =ᵐ[spatialMeasure]
      (fun z => (coreElement v hv : SliceJetL2) z) :=
  (coreElement_represents v hv).symm

/-- A named consistency witness, with the actual zero completed jet. -/
theorem representative_zero_agreement :
    (fun z => sliceEnergyJet (0 : SliceCorrection) z) =ᵐ[spatialMeasure]
      (fun z => ((0 : E3) : SliceJetL2) z) := by
  have he : coreElement (0 : SliceCorrection) sliceCore_zero = 0 := by
    simpa only [zero_smul] using coreElement_smul (0 : ℝ) sliceCore_zero
  simpa only [he] using representative_core_agreement (0 : SliceCorrection) sliceCore_zero

/-- All clauses of A1's conclusion hold for X = 0, with no assertion that
there exists a background satisfying the original guards. -/
theorem zero_representative (d : KWTargetApproximation.Data) :
    ∃ v : SliceCorrection,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH ∧
      value v =ᵐ[spatialMeasure] realize (0 : E3) ∧
      (fun z => sliceEnergyJet v z) =ᵐ[spatialMeasure]
        (fun z => ((0 : E3) : SliceJetL2) z) ∧
      Integrable (fun z => spatialDensity v z) spatialMeasure ∧
      (∫ z, spatialDensity v z ∂spatialMeasure) = ‖(0 : E3)‖^2 ∧
      ∀ z ∈ spatialH, KWE3HExt146.Hpt d v z = 0 := by
  obtain ⟨hi, he⟩ := representative_energy_of_jet 0 0 representative_zero_agreement
  refine ⟨0, ?_, representative_value_of_jet 0 0 representative_zero_agreement,
    representative_zero_agreement, hi, he, ?_⟩
  · have hzero : sliceValue (0 : SliceCorrection) = 0 := rfl
    rw [hzero]
    exact contDiffOn_const
  · have hz : KWE3HExt146.Hpt d (0 : SliceCorrection) = 0 := by
      simpa only [zero_smul] using KWE3HExt146.Hpt_smul d (0 : ℝ) (0 : SliceCorrection)
    intro z _
    exact congrFun hz z

end KerRealSeamA1A4743

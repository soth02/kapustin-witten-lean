import KerRealTypeIINormSplit804
import KerRealA1Completion875
import KerRealStep5RowA2Projection776
import KerRealStep5RowA0WeakJet776
set_option autoImplicit false
noncomputable section
namespace KerRealTypeIIKernelLifts897
open KWJoinObjects796 KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
open KerRealProjectionAlgebra800
open KerRealStep5RowA1SmoothRepresentative784

/-- Smoothness of the original Euclidean 24-value on the original open H. -/
theorem value_smoothOn (v : SliceCorrection)
    (hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (value v) spatialH := by
  apply (contDiffOn_piLp 2).mpr
  rintro ⟨t, i, k⟩
  fin_cases t
  · exact (contDiffOn_pi.mp (contDiffOn_pi.mp hv.fst i)) k
  · exact (contDiffOn_pi.mp (contDiffOn_pi.mp hv.snd i)) k

/-- Reverse the accepted row-map identification once the same jet is known. -/
theorem Hact_zero_of_smooth_jet (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C)
    (Y : E3) (v : SliceCorrection)
    (hj : (fun z => sliceEnergyJet v z) =ᵐ[spatialMeasure]
      (fun z => (Y : SliceJetL2) z))
    (hH : ∀ z ∈ spatialH, Hpt d v z = 0) :
    KWCoreLowerBoundTyped161.Hact d C hB Y = 0 := by
  have he := KWE3BoundOnRows176.E3_rowMap d
    (KWCoreLowerBoundTyped161.Hact d C hB) (KWE3WeakRows157.HA_core d hB) Y
  have hm : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH :=
    ae_restrict_mem (measurableSet_lt measurable_const (measurable_pi_apply 2))
  apply Lp.ext
  filter_upwards [he, hj, hm, Lp.coeFn_zero KWA3OutputL2.OutputValue spatialMeasure (p := (2 : ENNReal))]
    with z hez hjz hz hzero
  rw [hez, ← hjz, ← KWE3BoundOnRows176.Hpt_eq_rowMap d v z (ne_of_gt hz), hH z hz]
  simpa using hzero.symm

theorem typeII_kernel_lifts796
    (hp : Projection) (hw : WeakJet) (hr : SmoothRepresentative)
    (d : Data) (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (C : ℝ) (hB : BoundOn (Hpt d) C) (X : E3)
    (hker : KWCoreLowerBoundTyped161.Hact d C hB X = 0)
    (hI : proj 0 (realize X) =ᵐ[spatialMeasure] 0) :
    ∀ s : Fin 5, s ≠ 0 → ∃ Y : E3,
      realize Y =ᵐ[spatialMeasure] proj s (realize X) ∧
      KWCoreLowerBoundTyped161.Hact d C hB Y = 0 := by
  obtain ⟨v, hv, he, _hj, _hi, _hn, hH⟩ := hr d hd hs C hB X hker
  have hf := value_smoothOn v hv
  have hIa : proj 0 (value v) =ᵐ[spatialMeasure] 0 := by
    filter_upwards [he, hI] with z hez hIz
    exact (congrArg (projValue 0) hez).trans hIz
  have hIp : ∀ z ∈ spatialH, proj 0 (value v) z = 0 :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq (μ := volume) hIa openH
      ((projCLM 0).contDiff.comp_contDiffOn hf).continuousOn continuousOn_const
  have hsplit := KerRealTypeIINormSplit804.typeII_norm_split796 d (value v) hf hIp
  have hproj : ∀ s : Fin 5, s ≠ 0 → ∀ z ∈ spatialH,
      Hpt d (decode (proj s (value v))) z = 0 := by
    intro s hs0 z hz
    have hz0 : hnorm d (value v) z = 0 := by
      simp [hnorm, KerRealProjectionFibre776.decode_value, hH z hz]
    have ha := hsplit z hz
    have hn : ∀ t : Fin 5, 0 ≤ hnorm d (proj t (value v)) z := fun t => sq_nonneg _
    have heq : hnorm d (proj s (value v)) z = 0 := by
      have h1 : hnorm d (proj 1 (value v)) z = 0 := by linarith [hn 1, hn 2, hn 3, hn 4]
      have h2 : hnorm d (proj 2 (value v)) z = 0 := by linarith [hn 1, hn 2, hn 3, hn 4]
      have h3 : hnorm d (proj 3 (value v)) z = 0 := by linarith [hn 1, hn 2, hn 3, hn 4]
      have h4 : hnorm d (proj 4 (value v)) z = 0 := by linarith [hn 1, hn 2, hn 3, hn 4]
      fin_cases s
      · exact False.elim (hs0 rfl)
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    apply norm_eq_zero.mp
    have hnn := norm_nonneg (Hpt d (decode (proj s (value v))) z)
    unfold hnorm at heq
    nlinarith
  intro s hs0
  obtain ⟨hcore, PE, hPE, _hPEcore⟩ := hp (projCLM s)
  refine ⟨PE X, ?_, ?_⟩
  · exact hPE X
  · have hgs : ContDiffOn ℝ (∞ : WithTop ℕ∞) (proj s (value v)) spatialH :=
      (projCLM s).contDiff.comp_contDiffOn hf
    have hge : proj s (value v) =ᵐ[spatialMeasure] realize (PE X) := by
      filter_upwards [he, hPE X] with z hez hpez
      exact (congrArg (projValue s) hez).trans hpez.symm
    have hjg := jet_agreement_of_smooth_value (PE X) (proj s (value v)) hgs hge
    exact Hact_zero_of_smooth_jet d C hB (PE X) _ hjg (hproj s hs0)

end KerRealTypeIIKernelLifts897

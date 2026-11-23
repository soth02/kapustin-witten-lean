import A3SameCarrierRealization
import A3PhysicalSmoothLocal
import A3PhysicalWeakRows
import A3SmoothResidualContinuity

noncomputable section
namespace KWA3SmoothPointwiseEquations
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWTargetApproximation
open KWA3WeakValue KWA3WeakProduct KWA3LocalSmoothTests KWA3CoreIBP
open KWA3SmoothCoreTools KWA3SmoothWeakIdentification KWA3PhysicalWeakField
open KWA3PhysicalWeakRows KWA3PhysicalSmoothLocal KWAlignedAugmentedSource
open KWMinimumTarget KWStaticKWAlgebra KWStaticKWReconstruction KWOperatorConjugation
open MeasureTheory Set Filter
open scoped ContDiff Topology

theorem smooth_local_weak_derivative_identification (v : Correction)
    (hv : SmoothCorrection v) (dv : Point → Fin 4 → Slot → ℝ)
    (hweak : HasWeakDerivatives v dv)
    (hlocal : ∀ i a, LocallyIntegrableOn (fun p => dv p i a) halfSpace halfSpaceMeasure) :
    ∀ᵐ p ∂halfSpaceMeasure, ∀ i : Fin 4, ∀ a : Slot,
      D (fun q => coefficient v q a) i p = dv p i a := by
  letI : IsLocallyFiniteMeasure halfSpaceMeasure := by
    dsimp [halfSpaceMeasure]
    infer_instance
  apply (ae_all_iff).mpr
  intro i
  apply (ae_all_iff).mpr
  intro a
  have hb := smooth_coefficient v hv a
  have hDb : LocallyIntegrableOn (D (fun q => coefficient v q a) i)
      halfSpace halfSpaceMeasure := (D_contDiffOn _ hb i).continuousOn.locallyIntegrableOn
        halfSpace_open.measurableSet
  have hJ : LocallyIntegrableOn (fun p => dv p i a) halfSpace halfSpaceMeasure :=
    hlocal i a
  have he := scalar_tests_separate
    (fun p => D (fun q => coefficient v q a) i p-dv p i a) (hDb.sub hJ) (by
      intro f hf
      have h1 : Integrable (fun p => f p * D (fun q => coefficient v q a) i p)
          halfSpaceMeasure := by
        simpa only [mul_comm] using
          (((scalarTest_mul _ (D_contDiffOn _ hb i) f hf).1.continuous.integrable_of_hasCompactSupport
            (scalarTest_mul _ (D_contDiffOn _ hb i) f hf).2.1).mono_measure Measure.restrict_le_self)
      have h2 : Integrable (fun p => f p * dv p i a) halfSpaceMeasure := by
        simpa only [mul_comm] using (hweak f hf i a).2.1
      simp_rw [mul_sub]
      rw [integral_sub h1 h2]
      have hleft := smooth_interior_IBP _ hb f hf i
      have hright := (hweak f hf i a).2.2
      have hr : (∫ p, coefficient v p a * D f i p ∂halfSpaceMeasure) =
          -(∫ p, f p * dv p i a ∂halfSpaceMeasure) := by
        convert hright using 1
        congr 1
        apply integral_congr_ae
        filter_upwards [] with p
        ring
      have hl : (∫ p, coefficient v p a * D f i p ∂halfSpaceMeasure) =
          -(∫ p, f p * D (fun q => coefficient v q a) i p ∂halfSpaceMeasure) := by
        convert hleft using 1
        congr 1
        apply integral_congr_ae
        filter_upwards [] with p
        ring
      linarith)
  filter_upwards [he] with p hp
  exact sub_eq_zero.mp hp

theorem weak_derivatives_of_ae (v w : Correction) (dv : Point → Fin 4 → Slot → ℝ) (hw : HasWeakDerivatives w dv)
    (he : correctionValue v =ᵐ[halfSpaceMeasure] correctionValue w) :
    HasWeakDerivatives v dv := by
  intro f hf i a
  have hc : (fun p => coefficient v p a * D f i p) =ᵐ[halfSpaceMeasure]
      (fun p => coefficient w p a * D f i p) := by
    filter_upwards [he] with p hp
    have hcoef : coefficient v p a = coefficient w p a :=
      congrArg (fun z => stateCoefficient z a) hp
    exact congrArg (fun x : ℝ => x * D f i p) hcoef
  exact ⟨(hw f hf i a).1.congr hc.symm,(hw f hf i a).2.1,
    (integral_congr_ae hc).trans (hw f hf i a).2.2⟩


/-- Classical physical derivatives are recovered from equality of field values
and the actual carrier's local weak derivative identity. -/
theorem physical_smooth_derivatives (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (v : Correction) (hv : SmoothCorrection v)
    (he : correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X)) :
    ∀ᵐ p ∂halfSpaceMeasure, ∀ i : Fin 4, ∀ a : Slot,
      D (fun q => coefficient v q a) i p = physicalWeakDerivative d s nu hnu X p i a := by
  apply smooth_local_weak_derivative_identification v hv _
    (weak_derivatives_of_ae v _ _ (physicalField_weak_derivatives d s hg nu hnu X) he)
  intro i a
  rw [locallyIntegrableOn_iff halfSpace_open.isLocallyClosed]
  intro K hKH hK
  letI := compact_finite K hK
  exact (physical_derivative_local_memLp d s hg nu hnu X K hK i a).integrable (by norm_num)

/-- The actual weak rows of the physical representative agree almost everywhere
with the literal nonlinear augmented source of any smooth equal representative. -/
theorem actual_smooth_augmented_ae (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (v : Correction) (hB : SmoothCorrection (approximation d s)) (hv : SmoothCorrection v)
    (he : correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X))
    (hrows : physicalWeakRows (approximation d s) (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X) =ᵐ[halfSpaceMeasure] 0) :
    augmentedSource (approximation d s) v =ᵐ[halfSpaceMeasure] 0 := by
  have hd := physical_smooth_derivatives d s hg nu hnu X v hv he
  filter_upwards [hd,he,hrows,ae_restrict_mem halfSpace_open.measurableSet] with p hp heq hz hH
  have hB1 := (hB.fst.contDiffAt (halfSpace_open.mem_nhds hH)).differentiableAt (by simp)
  have hB2 := (hB.snd.contDiffAt (halfSpace_open.mem_nhds hH)).differentiableAt (by simp)
  have hv1 := (hv.fst.contDiffAt (halfSpace_open.mem_nhds hH)).differentiableAt (by simp)
  have hv2 := (hv.snd.contDiffAt (halfSpace_open.mem_nhds hH)).differentiableAt (by simp)
  rw [← physicalWeakRows_classical _ v p hB1 hB2 hv1 hv2]
  have hloc : weakLocalData v (fun q i a => D (fun r => coefficient v r a) i q) p =
      weakLocalData (physicalField d s nu X) (physicalWeakDerivative d s nu hnu X) p := by
    apply Prod.ext heq
    apply Prod.ext <;> funext axis i k <;> exact hp axis _
  simpa only [physicalWeakRows,hloc,heq] using hz

/-- Smoothness upgrades the actual carrier's weak KW/gauge equations to the
literal pointwise target rows. No pointwise equation, regularity import, graph
membership, or inverse is assumed. -/
theorem actual_smooth_pointwise (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (v : Correction) (hB : SmoothCorrection (approximation d s)) (hv : SmoothCorrection v)
    (he : correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X))
    (hrows : physicalWeakRows (approximation d s) (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X) =ᵐ[halfSpaceMeasure] 0) :
    GaugeOn d s v ∧ EquationsOn d s v := by
  have hae := actual_smooth_augmented_ae d s hg nu hnu X v hB hv he hrows
  have heq : EqOn (augmentedSource (approximation d s) v) 0 halfSpace :=
    Measure.eqOn_open_of_ae_eq (μ := volume) hae halfSpace_open
      (KWA3SmoothResidualContinuity.augmented_source_continuous _ _ hB hv) continuousOn_const
  constructor
  · intro p hp
    exact ((augmented_zero_iff _ v p).mp (heq hp)).2
  · intro p hp
    exact ((augmented_zero_iff _ v p).mp (heq hp)).1

end KWA3SmoothPointwiseEquations

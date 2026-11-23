import A3WeakDerivatives
import A3LocalSmoothTests
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
namespace KWA3SmoothWeakIdentification
open KWTargetPerturbation KWTargetEnergy KWRegularityImports
open KWA3WeakValue KWA3WeakDerivatives KWA3LocalSmoothTests KWA3CoreIBP
open KWA3SmoothCoreTools KWA3JetWeakTesting MeasureTheory Set Filter
open scoped ContDiff Topology

/-- Compact smooth interior tests separate locally integrable functions on the
actual half-space measure. No operator-domain or inverse hypothesis enters. -/
theorem scalar_tests_separate (g : Point → ℝ)
    (hg : LocallyIntegrableOn g halfSpace halfSpaceMeasure)
    (hz : ∀ f, scalarTest f → (∫ p, f p * g p ∂halfSpaceMeasure) = 0) :
    g =ᵐ[halfSpaceMeasure] 0 := by
  have h := halfSpace_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg
    (fun f hf hc hs => by simpa only [smul_eq_mul] using hz f ⟨hf,hc,hs⟩)
  filter_upwards [h,ae_restrict_mem halfSpace_open.measurableSet] with p hp hH
  exact hp hH

theorem smooth_coefficient (v : Correction) (hv : SmoothCorrection v) (a : Slot) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p => coefficient v p a) halfSpace := by
  by_cases ha : a.1 = 0
  · simpa [coefficient,ha] using (contDiffOn_pi.mp ((contDiffOn_pi.mp hv.fst) a.2.1)) a.2.2
  · simpa [coefficient,ha] using (contDiffOn_pi.mp ((contDiffOn_pi.mp hv.snd) a.2.1)) a.2.2

/-- A genuine compact interior derivative has integral zero, with no boundary
term at y=0. The proof uses integration by parts against the constant one. -/
theorem integral_D_test_zero (f : Point → ℝ) (hf : scalarTest f) (i : Fin 4) :
    (∫ p, D f i p ∂halfSpaceMeasure) = 0 := by
  have hd := scalarTest_derivative f hf i
  have hdf : Integrable (D f i) := hd.1.continuous.integrable_of_hasCompactSupport hd.2.1
  have hfi : Integrable f := hf.1.continuous.integrable_of_hasCompactSupport hf.2.1
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume)
    (by simpa only [mul_one,←D_eq_fderiv f hf.1 i] using hdf)
    (by simp : Integrable (fun p : Point => f p * fderiv ℝ (fun _ : Point => (1:ℝ)) p (coordinateVector i)) volume)
    (by simpa only [mul_one] using hfi)
    (hf.1.differentiable (by simp)) (differentiable_const (c := (1:ℝ)))
  have he0 : (∫ p, D f i p) = 0 := by
    simpa only [fderiv_const,Pi.zero_apply,ContinuousLinearMap.zero_apply,mul_zero,integral_zero,
      mul_one,←D_eq_fderiv f hf.1 i,neg_eq_zero] using he.symm
  rw [show (∫ p, D f i p ∂halfSpaceMeasure) = ∫ p, D f i p from
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp =>
      image_eq_zero_of_nmem_tsupport (fun hs => hp (hd.2.2 hs)))]
  exact he0

/-- A multiplier need only be smooth on H: the test localizes the product to
the actual globally smooth compact core before integration by parts. -/
theorem smooth_interior_IBP (b : Point → ℝ)
    (hb : ContDiffOn ℝ (∞ : WithTop ℕ∞) b halfSpace)
    (f : Point → ℝ) (hf : scalarTest f) (i : Fin 4) :
    (∫ p, b p * D f i p ∂halfSpaceMeasure) =
      -(∫ p, D b i p * f p ∂halfSpaceMeasure) := by
  have h1 : Integrable (fun p => D b i p * f p) halfSpaceMeasure :=
    ((scalarTest_mul _ (D_contDiffOn b hb i) f hf).1.continuous.integrable_of_hasCompactSupport
      (scalarTest_mul _ (D_contDiffOn b hb i) f hf).2.1).mono_measure Measure.restrict_le_self
  have h2 : Integrable (fun p => b p * D f i p) halfSpaceMeasure :=
    ((scalarTest_mul b hb _ (scalarTest_derivative f hf i)).1.continuous.integrable_of_hasCompactSupport
      (scalarTest_mul b hb _ (scalarTest_derivative f hf i)).2.1).mono_measure Measure.restrict_le_self
  have he := integral_D_test_zero _ (scalarTest_mul b hb f hf) i
  have hae : D (fun p => b p*f p) i =ᵐ[halfSpaceMeasure]
      (fun p => D b i p*f p+b p*D f i p) := by
    filter_upwards [ae_restrict_mem halfSpace_open.measurableSet] with p hp
    exact D_mul_on b hb f hf i p hp
  rw [integral_congr_ae hae,integral_add h1 h2] at he
  linarith

/-- Smooth representatives have the actual classical derivatives encoded by
their weak jets. Derivative equality is a conclusion, never a premise. -/
theorem smooth_weak_derivative_identification (v : Correction)
    (hv : SmoothCorrection v) (J : JetL2) (hweak : HasWeakJets v J) :
    ∀ᵐ p ∂halfSpaceMeasure, ∀ i : Fin 4, ∀ a : Slot,
      D (fun q => coefficient v q a) i p = J p (i.succ,a) := by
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
  have hJ : LocallyIntegrableOn (fun p => J p (i.succ,a)) halfSpace halfSpaceMeasure :=
    ((jet_slot_memLp J (i.succ,a)).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have he := scalar_tests_separate
    (fun p => D (fun q => coefficient v q a) i p-J p (i.succ,a)) (hDb.sub hJ) (by
      intro f hf
      have h1 : Integrable (fun p => f p * D (fun q => coefficient v q a) i p)
          halfSpaceMeasure := by
        simpa only [mul_comm] using
          (((scalarTest_mul _ (D_contDiffOn _ hb i) f hf).1.continuous.integrable_of_hasCompactSupport
            (scalarTest_mul _ (D_contDiffOn _ hb i) f hf).2.1).mono_measure Measure.restrict_le_self)
      have h2 : Integrable (fun p => f p * J p (i.succ,a)) halfSpaceMeasure := by
        simpa only [mul_comm] using (hweak f hf i a).2.1
      simp_rw [mul_sub]
      rw [integral_sub h1 h2]
      have hleft := smooth_interior_IBP _ hb f hf i
      have hright := (hweak f hf i a).2.2
      simp only [mul_comm] at hleft hright
      linarith)
  filter_upwards [he] with p hp
  exact sub_eq_zero.mp hp

theorem weak_jets_of_ae (v w : Correction) (J : JetL2) (hw : HasWeakJets w J)
    (he : correctionValue v =ᵐ[halfSpaceMeasure] correctionValue w) :
    HasWeakJets v J := by
  intro f hf i a
  have hc : (fun p => coefficient v p a * D f i p) =ᵐ[halfSpaceMeasure]
      (fun p => coefficient w p a * D f i p) := by
    filter_upwards [he] with p hp
    have hcoef : coefficient v p a = coefficient w p a :=
      congrArg (fun z => stateCoefficient z a) hp
    exact congrArg (fun x : ℝ => x * D f i p) hcoef
  exact ⟨(hw f hf i a).1.congr hc.symm,(hw f hf i a).2.1,
    (integral_congr_ae hc).trans (hw f hf i a).2.2⟩

/-- Applied to the actual normalized representative of the original carrier. -/
theorem normalized_smooth_derivatives (nu : ℝ) (X : EnergyCarrier nu)
    (v : Correction) (hv : SmoothCorrection v)
    (he : correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (valueField nu X)) :
    ∀ᵐ p ∂halfSpaceMeasure, ∀ i : Fin 4, ∀ a : Slot,
      D (fun q => coefficient v q a) i p = X.val p (i.succ,a) :=
  smooth_weak_derivative_identification v hv X.val
    (weak_jets_of_ae v _ X.val (valueField_weak_jets nu X) he)

/-- The complete original weighted jet is recovered, including its Hardy slots.
The only representative input is equality of values almost everywhere. -/
theorem normalized_smooth_represents (nu : ℝ) (X : EnergyCarrier nu)
    (u : Correction) (hu : SmoothCorrection u)
    (he : correctionValue (weightedCorrection nu u) =ᵐ[halfSpaceMeasure]
      correctionValue (valueField nu X)) : Represents nu u X.val := by
  have hd := normalized_smooth_derivatives nu X _ (weighted_smooth nu u hu) he
  filter_upwards [hd,he,valueField_hardy nu X] with p hp hv hh
  ext idx
  rcases idx with ⟨axis,a⟩
  have hc : coefficient (weightedCorrection nu u) p a = coefficient (valueField nu X) p a :=
    congrArg (fun z => stateCoefficient z a) hv
  fin_cases axis
  · change X.val p (0,a) = coefficient (weightedCorrection nu u) p a / p 3
    rw [hc,hh a]
  · exact (hp 0 a).symm
  · exact (hp 1 a).symm
  · exact (hp 2 a).symm
  · exact (hp 3 a).symm

end KWA3SmoothWeakIdentification

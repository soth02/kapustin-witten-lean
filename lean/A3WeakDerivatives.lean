import A3WeakValue
import A3JetWeakTesting

noncomputable section
namespace KWA3WeakDerivatives
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3EnergyCarrier
open KWA3WeakValue KWA3JetWeakTesting KWA3CoreIBP MeasureTheory Set Filter

/-- Every actual derivative slot is an L2 function, not a separately
postulated derivative field. -/
theorem jet_slot_memLp (J : JetL2) (a : Fin 5 × Slot) :
    MemLp (fun p => J p a) 2 halfSpaceMeasure :=
  (PiLp.proj (p := (2 : ENNReal)) (𝕜 := ℝ) (fun _ : Fin 5 × Slot => ℝ) a).comp_memLp' (Lp.memLp J)

/-- Integration by parts passes to the original closed energy carrier
because both test pairings are continuous in precisely its norm. -/
theorem carrier_pairing_identity (nu : ℝ) (X : EnergyCarrier nu)
    (f : Point → ℝ) (hf : scalarTest f) (i : Fin 4) (a : Slot) :
    hardyTestPairing f hf i a X.val = -derivativePairing f hf i a X.val := by
  have he := extension_unique nu
    ((hardyTestPairing f hf i a).comp (carrierInclusion nu))
    ((-derivativePairing f hf i a).comp (carrierInclusion nu))
    (fun u hu => core_pairing_identity nu u hu _
      (KWCoreEnergyFinite.coreRepresentative_represents nu u hu) f hf i a)
  exact congrArg (fun T => T X) he

/-- Concrete distributional derivatives on H, with both test integrals
guarded by proved integrability. No smoothness is asserted. -/
def HasWeakJets (v : Correction) (J : JetL2) : Prop :=
  ∀ (f : Point → ℝ), scalarTest f → ∀ (i : Fin 4) (a : Slot),
    Integrable (fun p => coefficient v p a * D f i p) halfSpaceMeasure ∧
    Integrable (fun p => J p (i.succ,a) * f p) halfSpaceMeasure ∧
    (∫ p, coefficient v p a * D f i p ∂halfSpaceMeasure) =
      -(∫ p, J p (i.succ,a) * f p ∂halfSpaceMeasure)

theorem valueField_weak_jets (nu : ℝ) (X : EnergyCarrier nu) :
    HasWeakJets (valueField nu X) X.val := by
  intro f hf i a
  have hl : (fun p => (p 3 * D f i p) * X.val p (0,a)) =ᵐ[halfSpaceMeasure]
      (fun p => coefficient (valueField nu X) p a * D f i p) := by
    filter_upwards [valueField_hardy_mul nu X] with p hp
    rw [hp a]
    ring
  have hr : (fun p => f p * X.val p (i.succ,a)) =
      (fun p => X.val p (i.succ,a) * f p) := by funext p; ring
  refine ⟨(jet_test_integrable _ (height_derivative_memLp f hf i) (0,a) X.val).congr hl,?_,?_⟩
  · simpa only [hr] using jet_test_integrable f (scalarTest_memLp f hf) (i.succ,a) X.val
  · have he := carrier_pairing_identity nu X f hf i a
    simp only [hardyTestPairing,derivativePairing,jetPairing_eq_integral] at he
    rw [integral_congr_ae hl,hr] at he
    exact he

/-- A real normalized L4 field with its actual Hardy values and L2 weak
derivatives is constructed for every element of the original carrier. -/
theorem carrier_has_weak_field (nu : ℝ) (X : EnergyCarrier nu) :
    ∃ v : Correction, MemLp (correctionValue v) 4 halfSpaceMeasure ∧
      (∀ᵐ p ∂halfSpaceMeasure, ∀ a : Slot, coefficient v p a / p 3 = X.val p (0,a)) ∧
      HasWeakJets v X.val :=
  ⟨valueField nu X,valueField_memLp nu X,valueField_hardy nu X,valueField_weak_jets nu X⟩

end KWA3WeakDerivatives

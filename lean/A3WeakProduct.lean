import A3WeakDerivatives
import A3LocalSmoothTests
import A3HeightWeightDerivative

noncomputable section
namespace KWA3WeakProduct
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3EnergyCarrier
open KWA3WeakValue KWA3WeakDerivatives KWA3JetWeakTesting KWA3CoreIBP
open KWA3LocalSmoothTests MeasureTheory Set Filter
open scoped Topology ContDiff

/-- Distributional derivative functions with explicit integrability for every
compact interior test. Unlike the normalized carrier this does not assert
that the derivatives are globally L2 after multiplication by a weight. -/
def HasWeakDerivatives (v : Correction) (dv : Point → Fin 4 → Slot → ℝ) : Prop :=
  ∀ f, scalarTest f → ∀ i a,
    Integrable (fun p => coefficient v p a * D f i p) halfSpaceMeasure ∧
    Integrable (fun p => dv p i a * f p) halfSpaceMeasure ∧
    (∫ p, coefficient v p a * D f i p ∂halfSpaceMeasure) =
      -(∫ p, dv p i a * f p ∂halfSpaceMeasure)

def scalarMultiply (b : Point → ℝ) (v : Correction) : Correction :=
  (fun p => b p • v.1 p, fun p => b p • v.2 p)

theorem coefficient_scalarMultiply (b : Point → ℝ) (v : Correction)
    (p : Point) (a : Slot) :
    coefficient (scalarMultiply b v) p a = b p * coefficient v p a := by
  simp only [scalarMultiply,coefficient]
  split <;> rfl

def productDerivative (b : Point → ℝ) (v : Correction) (J : JetL2)
    (p : Point) (i : Fin 4) (a : Slot) : ℝ :=
  b p * J p (i.succ,a) + D b i p * coefficient v p a

/-- The distributional product rule uses only the real closed-carrier Hardy
relation and weak derivatives. Smoothness is required of the multiplier,
never of the L4 representative. -/
theorem smooth_mul_weak_derivatives (b : Point → ℝ)
    (hb : ContDiffOn ℝ (∞ : WithTop ℕ∞) b halfSpace)
    (v : Correction) (J : JetL2)
    (hHardy : ∀ᵐ p ∂halfSpaceMeasure, ∀ a : Slot,
      coefficient v p a = p 3 * J p (0,a))
    (hWeak : HasWeakJets v J) :
    HasWeakDerivatives (scalarMultiply b v) (productDerivative b v J) := by
  intro f hf i a
  have hA : Integrable (fun p => b p * coefficient v p a * D f i p)
      halfSpaceMeasure := by
    apply (jet_test_integrable (fun p => p 3 * b p * D f i p)
      (height_mul_D_memLp b hb f hf i) (0,a) J).congr
    filter_upwards [hHardy] with p hp
    rw [hp a]
    ring
  have hB : Integrable (fun p => D b i p * coefficient v p a * f p)
      halfSpaceMeasure := by
    apply (jet_test_integrable (fun p => p 3 * D b i p * f p)
      (height_D_mul_memLp b hb f hf i) (0,a) J).congr
    filter_upwards [hHardy] with p hp
    rw [hp a]
    ring
  have hC : Integrable (fun p => b p * J p (i.succ,a) * f p)
      halfSpaceMeasure := by
    apply (jet_test_integrable (fun p => b p * f p)
      (scalarTest_memLp _ (scalarTest_mul b hb f hf)) (i.succ,a) J).congr
    filter_upwards [] with p
    ring
  have hD : Integrable (fun p => productDerivative b v J p i a * f p)
      halfSpaceMeasure := by
    exact (hC.add hB).congr (Filter.Eventually.of_forall (fun p => by
      dsimp [productDerivative]; ring))
  refine ⟨?_,hD,?_⟩
  · simpa only [coefficient_scalarMultiply] using hA
  have he := (hWeak (fun p => b p*f p) (scalarTest_mul b hb f hf) i a).2.2
  have hH : ∀ᵐ p ∂halfSpaceMeasure, p ∈ halfSpace :=
    ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet
  have hl : (fun p => coefficient v p a * D (fun q => b q*f q) i p) =ᵐ[halfSpaceMeasure]
      (fun p => D b i p * coefficient v p a * f p +
        b p * coefficient v p a * D f i p) := by
    filter_upwards [hH] with p hp
    rw [D_mul_on b hb f hf i p hp]
    ring
  have hr : (fun p => J p (i.succ,a) * (b p*f p)) =
      (fun p => b p * J p (i.succ,a) * f p) := by funext p; ring
  rw [integral_congr_ae hl, integral_add hB hA, hr] at he
  have hd : (fun p => productDerivative b v J p i a * f p) =
      (fun p => b p * J p (i.succ,a) * f p + D b i p * coefficient v p a * f p) := by
    funext p; dsimp [productDerivative]; ring
  simp only [coefficient_scalarMultiply]
  rw [hd,integral_add hC hB]
  linarith

/-- Every original completed carrier has the stated weak product derivative
for each multiplier smooth on the open half-space. -/
theorem carrier_smooth_mul (nu : ℝ) (X : EnergyCarrier nu) (b : Point → ℝ)
    (hb : ContDiffOn ℝ (∞ : WithTop ℕ∞) b halfSpace) :
    HasWeakDerivatives (scalarMultiply b (valueField nu X))
      (productDerivative b (valueField nu X) X.val) :=
  smooth_mul_weak_derivatives b hb _ _ (valueField_hardy_mul nu X)
    (valueField_weak_jets nu X)

/-- The Hardy relation converts the weight product term into the bounded
height shear. This is an identity of distributional derivative candidates. -/
theorem weight_productDerivative (nu : ℝ) (v : Correction) (J : JetL2)
    (p : Point) (hp : p ∈ halfSpace)
    (hHardy : ∀ a : Slot, coefficient v p a = p 3*J p (0,a))
    (i : Fin 4) (a : Slot) :
    productDerivative (fun q => weight nu (q 3)) v J p i a =
      weight nu (p 3) * (J p (i.succ,a) +
        if i=3 then nu/(1+p 3)*J p (0,a) else 0) := by
  unfold productDerivative
  rw [KWA3HeightWeightDerivative.D_weight nu p hp i,hHardy a]
  split_ifs
  · have hy : p 3 ≠ 0 := ne_of_gt (show 0 < p 3 from hp)
    have hd : 1+p 3 ≠ 0 := by linarith [show 0 < p 3 from hp]
    field_simp
    ring
  · ring

/-- Once the transported derivative functions have an actual L2 jet
representative, the local distributional statement is the original jet
predicate, with no stronger differentiability conclusion. -/
theorem hasWeakJets_of_ae_derivatives (v : Correction)
    (dv : Point → Fin 4 → Slot → ℝ) (J : JetL2)
    (hw : HasWeakDerivatives v dv)
    (hJ : ∀ᵐ p ∂halfSpaceMeasure, ∀ i a, dv p i a=J p (i.succ,a)) :
    HasWeakJets v J := by
  intro f hf i a
  obtain ⟨hl,hr,he⟩ := hw f hf i a
  have h : (fun p => dv p i a*f p) =ᵐ[halfSpaceMeasure]
      (fun p => J p (i.succ,a)*f p) := by
    filter_upwards [hJ] with p hp
    rw [hp i a]
  exact ⟨hl,hr.congr h,by simpa only [integral_congr_ae h] using he⟩

end KWA3WeakProduct

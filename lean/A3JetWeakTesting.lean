import A3CoreIBP
import A3EnergyCarrier
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
namespace KWA3JetWeakTesting
open KWTargetPerturbation KWTargetEnergy KWRegularityImports
open KWA3CoreIBP KWA3EnergyCarrier MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ContDiff

private def singleLinear (a : Fin 5 × Slot) : ℝ →ₗ[ℝ] JetValue where
  toFun := EuclideanSpace.single a
  map_add' x y := by ext i; simp [EuclideanSpace.single_apply]; split_ifs <;> simp
  map_smul' x y := by ext i; simp [EuclideanSpace.single_apply]

private def singleMap (a : Fin 5 × Slot) : ℝ →L[ℝ] JetValue :=
  (singleLinear a).toContinuousLinearMap

def testRepresentative (g : Point → ℝ) (hg : MemLp g 2 halfSpaceMeasure)
    (a : Fin 5 × Slot) : JetL2 :=
  ((singleMap a).comp_memLp' hg).toLp (fun p => EuclideanSpace.single a (g p))

def jetPairing (g : Point → ℝ) (hg : MemLp g 2 halfSpaceMeasure)
    (a : Fin 5 × Slot) : JetL2 →L[ℝ] ℝ :=
  innerSL ℝ (testRepresentative g hg a)

private theorem inner_ae (g : Point → ℝ) (hg : MemLp g 2 halfSpaceMeasure)
    (a : Fin 5 × Slot) (X : JetL2) :
    (fun p => ⟪testRepresentative g hg a p, X p⟫_ℝ) =ᵐ[halfSpaceMeasure]
      (fun p => g p * X p a) := by
  filter_upwards [((singleMap a).comp_memLp' hg).coeFn_toLp] with p hp
  change testRepresentative g hg a p = EuclideanSpace.single a (g p) at hp
  rw [hp, EuclideanSpace.inner_single_left]
  simp

theorem jet_test_integrable (g : Point → ℝ) (hg : MemLp g 2 halfSpaceMeasure)
    (a : Fin 5 × Slot) (X : JetL2) :
    Integrable (fun p => g p * X p a) halfSpaceMeasure :=
  (L2.integrable_inner (𝕜 := ℝ) (testRepresentative g hg a) X).congr
    (inner_ae g hg a X)

theorem jetPairing_eq_integral (g : Point → ℝ) (hg : MemLp g 2 halfSpaceMeasure)
    (a : Fin 5 × Slot) (X : JetL2) :
    jetPairing g hg a X = ∫ p, g p * X p a ∂halfSpaceMeasure := by
  rw [jetPairing, innerSL_apply, L2.inner_def]
  exact integral_congr_ae (inner_ae g hg a X)

theorem scalarTest_memLp (f : Point → ℝ) (hf : scalarTest f) :
    MemLp f 2 halfSpaceMeasure :=
  (hf.1.continuous.memLp_of_hasCompactSupport hf.2.1).mono_measure
    Measure.restrict_le_self

theorem height_derivative_memLp (f : Point → ℝ) (hf : scalarTest f) (i : Fin 4) :
    MemLp (fun p => p 3 * D f i p) 2 halfSpaceMeasure := by
  have hc : HasCompactSupport (fun p : Point => p 3 * D f i p) :=
    (D_compact f hf.1 hf.2.1 i).mono (by intro p hp hz; exact hp (by simp [hz]))
  exact ((continuous_apply 3).mul (D_smooth f hf.1 i).continuous).memLp_of_hasCompactSupport hc
    |>.mono_measure Measure.restrict_le_self

def derivativePairing (f : Point → ℝ) (hf : scalarTest f) (i : Fin 4) (a : Slot) :
    JetL2 →L[ℝ] ℝ := jetPairing f (scalarTest_memLp f hf) (i.succ,a)

def hardyTestPairing (f : Point → ℝ) (hf : scalarTest f) (i : Fin 4) (a : Slot) :
    JetL2 →L[ℝ] ℝ := jetPairing (fun p => p 3 * D f i p)
      (height_derivative_memLp f hf i) (0,a)

theorem derivativePairing_eq_integral (f : Point → ℝ) (hf : scalarTest f)
    (i : Fin 4) (a : Slot) (X : JetL2) :
    derivativePairing f hf i a X = ∫ p, f p * X p (i.succ,a) ∂halfSpaceMeasure :=
  jetPairing_eq_integral f (scalarTest_memLp f hf) (i.succ,a) X

theorem hardyTestPairing_eq_integral (f : Point → ℝ) (hf : scalarTest f)
    (i : Fin 4) (a : Slot) (X : JetL2) :
    hardyTestPairing f hf i a X = ∫ p, (p 3 * D f i p) * X p (0,a) ∂halfSpaceMeasure :=
  jetPairing_eq_integral _ (height_derivative_memLp f hf i) (0,a) X

theorem derivative_test_integrable (f : Point → ℝ) (hf : scalarTest f)
    (i : Fin 4) (a : Slot) (X : JetL2) :
    Integrable (fun p => f p * X p (i.succ,a)) halfSpaceMeasure :=
  jet_test_integrable f (scalarTest_memLp f hf) (i.succ,a) X

theorem hardy_derivative_test_integrable (f : Point → ℝ) (hf : scalarTest f)
    (i : Fin 4) (a : Slot) (X : JetL2) :
    Integrable (fun p => (p 3 * D f i p) * X p (0,a)) halfSpaceMeasure :=
  jet_test_integrable _ (height_derivative_memLp f hf i) (0,a) X

theorem weighted_core_IBP (nu : ℝ) (u : Correction) (hu : core u)
    (f : Point → ℝ) (hf : scalarTest f) (i : Fin 4) (a : Slot) :
    (∫ p, coefficient (weightedCorrection nu u) p a * D f i p ∂halfSpaceMeasure) =
      -(∫ p, D (fun q => coefficient (weightedCorrection nu u) q a) i p * f p
        ∂halfSpaceMeasure) := by
  have hw := KWA2WeightedCore.core_weighted nu u hu
  obtain ⟨hc,hcc,hH⟩ := coefficient_core (weightedCorrection nu u) hw a
  have hleft : (∫ p, coefficient (weightedCorrection nu u) p a * D f i p ∂halfSpaceMeasure) =
      ∫ p, coefficient (weightedCorrection nu u) p a * D f i p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have hz : coefficient (weightedCorrection nu u) p a = 0 :=
      @image_eq_zero_of_nmem_tsupport Point ℝ _ _ (fun q => coefficient (weightedCorrection nu u) q a) p (fun h => hp (hH h))
    simp [hz]
  rw [hleft]
  change _ = -(∫ p, KWStaticKWDerivatives.coordDeriv
    (fun q => coefficient (weightedCorrection nu u) q a) p i * f p ∂halfSpaceMeasure)
  rw [core_product_integral _ hw a i]
  exact integral_mul_D _ f hc hf.1 hcc hf.2.1 i

theorem core_pairing_identity (nu : ℝ) (u : Correction) (hu : core u)
    (X : JetL2) (hX : Represents nu u X) (f : Point → ℝ) (hf : scalarTest f)
    (i : Fin 4) (a : Slot) :
    hardyTestPairing f hf i a X = -derivativePairing f hf i a X := by
  rw [hardyTestPairing, derivativePairing, jetPairing_eq_integral, jetPairing_eq_integral]
  have hH : ∀ᵐ p ∂halfSpaceMeasure, p ∈ halfSpace := ae_restrict_mem (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  have hleft : (fun p => (p 3 * D f i p) * X p (0,a)) =ᵐ[halfSpaceMeasure]
      (fun p => coefficient (weightedCorrection nu u) p a * D f i p) := by
    filter_upwards [hX,hH] with p hp hpos
    rw [hp,energyJet_hardy]
    have hy : p 3 ≠ 0 := ne_of_gt (show 0 < p 3 from hpos)
    field_simp
    ring
  have hright : (fun p => f p * X p (i.succ,a)) =ᵐ[halfSpaceMeasure]
      (fun p => D (fun q => coefficient (weightedCorrection nu u) q a) i p * f p) := by
    filter_upwards [hX] with p hp
    rw [hp,energyJet_derivative]
    exact mul_comm _ _
  rw [integral_congr_ae hleft,integral_congr_ae hright]
  exact weighted_core_IBP nu u hu f hf i a

end KWA3JetWeakTesting


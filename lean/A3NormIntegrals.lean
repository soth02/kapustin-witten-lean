import A3CoreCoerciveUniqueness
import A3TransverseSymmetry
import A3SliceMeasure
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
namespace KWA3NormIntegrals
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWRegularityImports KWCoreEnergyFinite KWA2CoreSobolev KWA3EnergyCarrier
open KWA3OutputL2 KWA3StaticCore KWWeightedAugmentedSource KWA1Operator
open KWA3StaticTimeSplit KWA3TransverseSymmetry KWA3StaticSlices KWA3SliceMeasure
open MeasureTheory Filter
open scoped InnerProductSpace

theorem weightedCorrection_zero (u : Correction) : weightedCorrection 0 u=u := by
  ext p i k <;> simp [weightedCorrection,weight]

theorem weightedOutput_zero (f : KWAlignedAugmentedSource.Output) : weightedOutput 0 f=f := by
  ext p r k
  simp [weightedOutput,weight]

def normalizedLinear : OutputValue →ₗ[ℝ] OutputValue where
  toFun v := pack (normalize (unpack v))
  map_add' v w := by
    change pack (normalize (unpack v + unpack w)) = _
    rw [normalize_add]
    ext i
    rfl
  map_smul' c v := by
    ext i
    rcases i with ⟨r,k⟩
    fin_cases r <;> simp [pack,unpack,KWA3StaticTimeSplit.normalize]

def normalizedMap : OutputValue →L[ℝ] OutputValue :=
  normalizedLinear.toContinuousLinearMap

theorem normalizedMap_pack (v : KWAlignedAugmentedSource.Value) :
    normalizedMap (pack v)=pack (normalize v) := rfl

theorem normalizedMap_isometry (v : OutputValue) : ‖normalizedMap v‖=‖v‖ := by
  change ‖pack (normalize (unpack v))‖=‖v‖
  rw [normalize_pack_norm]
  rfl

theorem static_density_integrable (d : Data) (hs : ScalarSmooth d)
    (u : Correction) (hu : Core u) :
    Integrable (fun p => KWAlignedAugmentedSource.density (staticLinear d u p))
      halfSpaceMeasure := by
  have h := static_output_memLp d hs 0 u hu
  have hi := (memLp_two_iff_integrable_sq_norm h.1).mp h
  simpa only [weightedOutput_zero,pack_norm_sq] using hi

/-- Fubini's outer integral is integrable for actual restricted half-space inputs. -/
theorem slice_integral_integrable (f : Point → ℝ)
    (hf : Integrable f halfSpaceMeasure) :
    Integrable (fun t : ℝ => ∫ z, f (insertTime t z) ∂spatialMeasure) := by
  have hp := (insertTime_measurePreserving.integrable_comp hf.aestronglyMeasurable).mpr hf
  exact hp.integral_prod_left

theorem density_add (v w : KWAlignedAugmentedSource.Value) :
    KWAlignedAugmentedSource.density (v+w)=
      KWAlignedAugmentedSource.density v+KWAlignedAugmentedSource.density w+
        2*pairing v w := by
  simp only [KWAlignedAugmentedSource.density,pairing,Pi.add_apply]
  simp_rw [add_sq,Finset.sum_add_distrib,Finset.mul_sum]
  ring

/-- Exact real integral of the existing120-slot core representative norm. -/
theorem core_norm_sq (u : Correction) (hu : Core u) :
    ‖coreElement 0 u hu‖^2 = ∫ p, KWTargetEnergy.density u p ∂halfSpaceMeasure := by
  change ‖coreRepresentative 0 u hu‖^2 = _
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coreRepresentative_represents 0 u hu] with p hp
  rw [hp,real_inner_self_eq_norm_sq,energyJet_norm_sq,weightedCorrection_zero]

/-- Exact real integral of the actual packed static output norm. -/
theorem static_norm_sq (d : Data) (hs : ScalarSmooth d) (u : Correction) (hu : Core u) :
    ‖staticCoreOutput d hs 0 u hu‖^2 =
      ∫ p, KWAlignedAugmentedSource.density (staticLinear d u p) ∂halfSpaceMeasure := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [staticCoreOutput_represents d hs 0 u hu] with p hp
  rw [hp,real_inner_self_eq_norm_sq,pack_norm_sq,weightedOutput_zero]

end KWA3NormIntegrals


import A3SliceMeasure
import A3CoreIBP
import A3TransverseSymmetry
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual transverse Hardy/gradient energy and its four-dimensional
decomposition. The slice derivatives are literal coordinate derivatives of
the field, not supplied arrays. Core integrability is derived below. -/
noncomputable section
namespace KWA3SliceEnergy
open KWTargetPerturbation KWTargetEnergy KWStaticKWAlgebra
open KWRegularityImports KWA2CoreSobolev KWA3StaticSlices KWA3StaticTimeSplit
open KWA3SliceCore KWA3SliceMeasure KWA3CoreIBP MeasureTheory Set
open KWStaticKWDerivatives (coordDeriv)
open scoped ContDiff ENNReal

def fieldSpatialDensity (A : SliceField) (z : SpatialPoint) : ℝ :=
  ∑ i : Fin 4, ∑ k : Fin 3,
    ((∑ axis : Fin 3, (spatialCoordDeriv (fun q => A q i k) z axis)^2)
      + (A z i k / z 2)^2)

def spatialDensity (v : SliceCorrection) (z : SpatialPoint) : ℝ :=
  fieldSpatialDensity v.1 z + fieldSpatialDensity v.2 z

def timeDensity (u : Correction) (p : Point) : ℝ :=
  KWAlignedAugmentedSource.density (timeDerivative u p)

def transverseDensity (u : Correction) (p : Point) : ℝ :=
  spatialDensity (restrictCorrection u (p 0)) (spatialPart p)

theorem spatialDensity_nonneg (v : SliceCorrection) (z : SpatialPoint) :
    0 ≤ spatialDensity v z := by
  unfold spatialDensity fieldSpatialDensity
  positivity

theorem timeDensity_nonneg (u : Correction) (p : Point) :
    0 ≤ timeDensity u p := by
  unfold timeDensity KWAlignedAugmentedSource.density
  positivity

set_option maxHeartbeats 0 in
theorem timeDensity_slots (u : Correction) (p : Point) :
    timeDensity u p = ∑ a : Slot, (coordDeriv (fun q => coefficient u q a) p 0)^2 := by
  simp [timeDensity, KWAlignedAugmentedSource.density, timeDerivative,
    KWStaticKWReconstruction.derivatives, coefficient, Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 0 in
theorem density_split (u : Correction) (t : ℝ) (z : SpatialPoint) :
    KWTargetEnergy.density u (insertTime t z) =
      timeDensity u (insertTime t z) + spatialDensity (restrictCorrection u t) z := by
  have hs (A : Field) (i : Fin 4) (k : Fin 3) (axis : Fin 3) :
      spatialCoordDeriv (fun q => A (insertTime t q) i k) z axis =
        coordDeriv (fun q => A q i k) (insertTime t z) axis.succ :=
    spatial_derivative_restrict (fun q => A q i k) t z axis
  have hy : insertTime t z 3 = z 2 := rfl
  simp [KWTargetEnergy.density, fieldDensity, spatialDensity, fieldSpatialDensity,
    timeDensity, KWAlignedAugmentedSource.density, timeDerivative,
    KWStaticKWReconstruction.derivatives, restrictCorrection,
    hs, hy, Fin.sum_univ_succ]
  ring

theorem density_split_point (u : Correction) (p : Point) :
    KWTargetEnergy.density u p = timeDensity u p + transverseDensity u p := by
  simpa only [insertTime_spatialPart, transverseDensity] using
    density_split u (p 0) (spatialPart p)

theorem transverseDensity_insertTime (u : Correction) (t : ℝ) (z : SpatialPoint) :
    transverseDensity u (insertTime t z) = spatialDensity (restrictCorrection u t) z := rfl

theorem energyJet_split (u : Correction) (t : ℝ) (z : SpatialPoint) :
    ‖energyJet 0 u (insertTime t z)‖^2 =
      timeDensity u (insertTime t z) + spatialDensity (restrictCorrection u t) z := by
  have hw : weightedCorrection 0 u = u := by
    ext p i k <;> simp [weightedCorrection,weight]
  rw [energyJet_norm_sq, hw, density_split]

/-- Integrability is a consequence of the literal compact core, using
the already proved120-slot L2 membership. -/
theorem density_integrable (u : Correction) (hu : Core u) :
    Integrable (KWTargetEnergy.density u) halfSpaceMeasure := by
  have h := KWCoreEnergyFinite.energyJet_memLp 0 u hu
  have hi := (memLp_two_iff_integrable_sq_norm h.1).mp h
  have hw : weightedCorrection 0 u = u := by
    ext p i k <;> simp [weightedCorrection,weight]
  simpa only [energyJet_norm_sq, hw] using hi

theorem timeDensity_integrable (u : Correction) (hu : Core u) :
    Integrable (timeDensity u) halfSpaceMeasure := by
  have hi : Integrable (fun p => ∑ a : Slot,
      (coordDeriv (fun q => coefficient u q a) p 0)^2) volume := by
    apply integrable_finset_sum
    intro a _
    obtain ⟨hf,hc,_⟩ := coefficient_core u hu a
    have hd := (D_smooth _ hf 0).continuous
    have hdc := D_compact _ hf hc 0
    exact (hd.pow 2).integrable_of_hasCompactSupport
      (hdc.mono (by intro p hp hz; exact hp (by simp [hz])))
  simpa only [←timeDensity_slots] using hi.mono_measure Measure.restrict_le_self

theorem transverseDensity_integrable (u : Correction) (hu : Core u) :
    Integrable (transverseDensity u) halfSpaceMeasure := by
  have he : transverseDensity u =
      fun p => KWTargetEnergy.density u p - timeDensity u p := by
    funext p
    rw [density_split_point]
    ring
  rw [he]
  exact (density_integrable u hu).sub (timeDensity_integrable u hu)

theorem spatial_energy_integrable (u : Correction) (hu : Core u) :
    Integrable (fun t : ℝ =>
      ∫ z, spatialDensity (restrictCorrection u t) z ∂spatialMeasure) volume := by
  have hi := transverseDensity_integrable u hu
  have hp := (insertTime_measurePreserving.integrable_comp hi.aestronglyMeasurable).mpr hi
  simpa only [Function.comp_apply, transverseDensity_insertTime] using hp.integral_prod_left

/-- Fubini for the literal transverse energy, with all integrability
derived from Core and the actual restricted half-space measure. -/
theorem integrated_energy_split (u : Correction) (hu : Core u) :
    (∫ p, KWTargetEnergy.density u p ∂halfSpaceMeasure) =
      (∫ p, timeDensity u p ∂halfSpaceMeasure) +
      ∫ t : ℝ, ∫ z, spatialDensity (restrictCorrection u t) z ∂spatialMeasure := by
  calc
    _ = ∫ p, timeDensity u p + transverseDensity u p ∂halfSpaceMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (density_split_point u)
    _ = (∫ p, timeDensity u p ∂halfSpaceMeasure) +
        ∫ p, transverseDensity u p ∂halfSpaceMeasure :=
      integral_add (timeDensity_integrable u hu) (transverseDensity_integrable u hu)
    _ = _ := by
      rw [integral_slices _ (transverseDensity_integrable u hu)]
      rfl

end KWA3SliceEnergy

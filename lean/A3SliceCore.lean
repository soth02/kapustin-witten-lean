import A3StaticSlices
import A2CoreSobolev

/-! Actual slices of the four-dimensional compact interior core. The same
compact spatial set contains the support of every time slice. -/
noncomputable section
namespace KWA3SliceCore
open KWA3StaticSlices KWA2CoreSobolev KWTargetPerturbation
open KWStaticKWAlgebra Set
open scoped ContDiff

def sliceValue (v : SliceCorrection) (z : SpatialPoint) : Fields × Fields :=
  (v.1 z, v.2 z)

def spatialH : Set SpatialPoint := {z | 0 < z 2}

def SliceCore (v : SliceCorrection) : Prop :=
  ContDiff ℝ (∞ : WithTop ℕ∞) (sliceValue v) ∧
  HasCompactSupport (sliceValue v) ∧ tsupport (sliceValue v) ⊆ spatialH

theorem insertTime_smooth (t : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (insertTime t) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [insertTime] using (contDiff_const :
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : SpatialPoint => t))
  · simpa [insertTime] using (contDiff_apply ℝ ℝ j)

theorem spatialPart_continuous : Continuous spatialPart := by
  exact continuous_pi (fun j => continuous_apply j.succ)

theorem slice_support_preimage (u : Correction) (t : ℝ) :
    tsupport (sliceValue (restrictCorrection u t)) ⊆
      insertTime t ⁻¹' tsupport (correctionValue u) := by
  apply closure_minimal
  · intro z hz
    apply subset_closure
    exact hz
  · exact isClosed_closure.preimage (insertTime_smooth t).continuous

theorem slice_support_spatial_image (u : Correction) (t : ℝ) :
    tsupport (sliceValue (restrictCorrection u t)) ⊆
      spatialPart '' tsupport (correctionValue u) := by
  intro z hz
  exact ⟨insertTime t z, slice_support_preimage u t hz,
    spatialPart_insertTime t z⟩

theorem restrict_core (u : Correction) (hu : Core u) (t : ℝ) :
    SliceCore (restrictCorrection u t) := by
  refine ⟨hu.1.comp (insertTime_smooth t), ?_, ?_⟩
  · exact (hu.2.1.image spatialPart_continuous).of_isClosed_subset
      isClosed_closure (slice_support_spatial_image u t)
  · intro z hz
    exact hu.2.2 (slice_support_preimage u t hz)

theorem uniform_compact_slice_support (u : Correction) (hu : Core u) :
    ∃ K : Set SpatialPoint, IsCompact K ∧ K ⊆ spatialH ∧
      ∀ t : ℝ, tsupport (sliceValue (restrictCorrection u t)) ⊆ K := by
  refine ⟨spatialPart '' tsupport (correctionValue u),
    hu.2.1.image spatialPart_continuous, ?_, slice_support_spatial_image u⟩
  rintro z ⟨p, hp, rfl⟩
  exact hu.2.2 hp

end KWA3SliceCore

import CapBasis341

set_option autoImplicit false
noncomputable section
open Set KWAlignedAugmentedSource KWA3StaticSlices KWA3OutputL2

namespace KWCapBasisConsumer341

/-- Euclidean radius, not the finite-Pi supremum norm. -/
noncomputable def radius (z : SpatialPoint) : ℝ :=
  Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)

/-- Literal closed cap in coret-contract323 PROOF section 3. -/
noncomputable def cap (R h : ℝ) : Set SpatialPoint :=
  {z | radius z ≤ 2 * R + 2 ∧ h / 2 ≤ z 2}

theorem cap_subset_spatialH (R h : ℝ) (hh : 0 < h) :
    cap R h ⊆ KWA3SliceCore.spatialH := by
  intro z hz
  change 0 < z 2
  have hy := hz.2
  linarith

/-- Compactness is the explicit consumer guard; the potential bound is derived. -/
theorem cap_potential_bound (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (R h : ℝ) (hR : 0 ≤ R) (hh : 0 < h)
    (hK : IsCompact (cap R h)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ cap R h, ∀ u : Value,
      ‖pack (KWA3TransverseSymmetry.potential d x u)‖ ≤ B * ‖pack u‖ :=
  KWCapBasis341.compact_potential_bound d hs (cap R h) hK
    (cap_subset_spatialH R h hh)

end KWCapBasisConsumer341

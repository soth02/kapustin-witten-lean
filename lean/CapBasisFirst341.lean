import CapArrow338

set_option autoImplicit false
noncomputable section
open Set KWAlignedAugmentedSource KWA3StaticSlices KWA3OutputL2
open KWA3TransverseSymmetry

namespace KWCapBasis341

noncomputable def basisInput (r : Fin 8) (k : Fin 3) : Value :=
  Pi.single r (Pi.single k 1)

/-- One fixed scalar coefficient, bounded without a nonempty-set assumption. -/
theorem coefficient_bound (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (K : Set SpatialPoint)
    (hK : IsCompact K) (hH : K ⊆ KWA3SliceCore.spatialH)
    (u : Value) (r : Fin 8) (k : Fin 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, |potential d x u r k| ≤ M := by
  have hc := (KWCapArrow338.potential_coordinate_continuousOn d hs u r k).mono hH
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc.abs
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)

/-- Literal first discriminator at input e_(0,0), output (0,0). -/
theorem first_basis_coefficient_bound (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (K : Set SpatialPoint)
    (hK : IsCompact K) (hH : K ⊆ KWA3SliceCore.spatialH) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K,
      |potential d x (basisInput 0 0) 0 0| ≤ M :=
  coefficient_bound d hs K hK hH (basisInput 0 0) 0 0

theorem potential_zero (d : KWTargetApproximation.Data) (x : SpatialPoint) :
    potential d x (0 : Value) = 0 := by
  have hz := KWCapBound333.fibre_smul
    ((staticSliceBackground d).1 x) ((staticSliceBackground d).2 x) 0 (0 : Value)
  simpa only [zero_smul, KWCapArrow338.potential_eq_fibre] using hz

end KWCapBasis341

import A3PhysicalResidual
import A3AlignedPullbackSmooth

noncomputable section
namespace KWA3PhysicalUnique
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3CoreCoerciveUniqueness KWA3ActualAlignedUniqueness
open KWA3AlignedPullbackSmooth KWA3PhysicalRoundtrip KWA3PhysicalResidual

/-- The original physical Unique conjunct, with its original unweighted
competitor class. The coercive estimate and scalar I0 remain visible inputs.
This theorem does not construct a solution. -/
theorem uniform_physical_unique (d : Data) (hd : ValidData d)
    (hI : KWTargetScalarImport.I0 d) (C : ℝ) (hC : 0 ≤ C)
    (hc : CoreLowerBound d hI.smooth 0 C) :
    ∃ r : ℝ, 0 < r ∧ ∃ rho : ℝ, 0 < rho ∧
      ∀ s : Amplitude, amplitudeSize s ≤ rho → Unique d r s := by
  obtain ⟨r,hr,ru,hru,hu⟩ := uniform_actual_aligned_uniqueness d hd hI C hC hc
  obtain ⟨rg,hrg,hgeom⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨r,hr,min ru (rg/2),lt_min hru (half_pos hrg),?_⟩
  intro s hs v w hv hw
  have hg := (hgeom s (lt_of_le_of_lt (hs.trans (min_le_right _ _)) (by linarith))).1
  apply aligned_agreement_implies_physical d s hg v w
  apply hu s (hs.trans (min_le_left _ _))
    (alignedCorrection d s v) (alignedCorrection d s w)
    (aligned_smooth d s hg v hv.1) (aligned_smooth d s hg w hw.1)
    hv.2.2.2 hw.2.2.2
  intro p hp
  rw [competitor_aligned_residual d r s hg v hv p hp,
    competitor_aligned_residual d r s hg w hw p hp]

end KWA3PhysicalUnique

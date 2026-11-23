import P4ActualLocalL8

noncomputable section
set_option autoImplicit false
namespace KWP8LocalDomain
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWWeakClifford KWP4LocalCutoff MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- Choose fresh small L4 support inside any given interior neighborhood.
The neighborhood is fixed before the cutoff, and the cutoff before truncation. -/
theorem entry_small_support_cutoff_within
    (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X) (p : Point) (hp : p∈halfSpace)
    (N : Set Point) (hNo : IsOpen N) (hNp : p∈N)
    (δ : ℝ≥0∞) (hδ : 0<δ) :
    ∃η : Point→ℝ,scalarTest η ∧ (∀q,0≤η q∧η q≤1) ∧ η p=1 ∧
      tsupport η⊆N ∧ eLpNorm (fieldVector (physicalField d s nu X)) 4
        (halfSpaceMeasure.restrict (tsupport η))<δ := by
  obtain ⟨r,hr,hrH,hn⟩ := he.2.2.2.1 p hp δ hδ
  have hpr : p∈euclideanBall p r := by
    change ‖(WithLp.equiv 2 Point).symm (p-p)‖<r
    rw [sub_self]
    change ‖(0:EuclideanSpace ℝ (Fin 4))‖<r
    simpa only [norm_zero] using hr
  have hnh := inter_mem ((euclideanBall_open p r).mem_nhds hpr) (hNo.mem_nhds hNp)
  obtain ⟨η,hs,hc,hd,hrange,hη⟩ := exists_smooth_tsupport_subset hnh
  refine ⟨η,⟨hd,hc,(hs.trans inter_subset_left).trans hrH⟩,
    fun q=>hrange (mem_range_self q),hη,hs.trans inter_subset_right,?_⟩
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono
    (hs.trans inter_subset_left) le_rfl)).trans_lt hn

/-- The already-certified L8 neighborhood provides the exact higher moment
on a freshly shrunken support, while the original L4 norm supplies smallness. -/
theorem entry_small_support_L8_cutoff
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X) (p : Point) (hp : p∈halfSpace)
    (δ : ℝ≥0∞) (hδ : 0<δ) :
    ∃η : Point→ℝ,scalarTest η ∧ (∀q,0≤η q∧η q≤1) ∧ η p=1 ∧
      MemLp (fieldVector (physicalField d s nu X)) 8
        (halfSpaceMeasure.restrict (tsupport η)) ∧
      eLpNorm (fieldVector (physicalField d s nu X)) 4
        (halfSpaceMeasure.restrict (tsupport η))<δ := by
  obtain ⟨N,hNo,hNp,_,hu⟩ := KWP4ActualGain.actual_local_L8 d s hg nu hnu X he p hp
  obtain ⟨η,hη,hr,hpη,hsub,hs⟩ :=
    entry_small_support_cutoff_within d s nu hnu X he p hp N hNo hNp δ hδ
  refine ⟨η,hη,hr,hpη,?_,hs⟩
  have hv := hu.mono_measure (Measure.restrict_mono hsub le_rfl)
  rwa [show halfSpaceMeasure.restrict (tsupport η)=volume.restrict (tsupport η) from
    Measure.restrict_restrict_of_subset hη.2.2]

end KWP8LocalDomain

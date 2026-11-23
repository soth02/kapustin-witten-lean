import A3PhysicalLocalL4
import A3LocalFourthPower

noncomputable section
namespace KWA3PhysicalLocalSmallness
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3PhysicalLocalL4 KWA3LocalFourthPower
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

/-- The L4 mass of the actual weak physical field tends to zero on
shrinking interior neighborhoods. The field is fixed before the radius
shrinks; this is not a uniform boundary-height estimate. -/
theorem physical_ball_l4_tendsto (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) (p : Point) :
    Tendsto (fun r : ℝ => eLpNorm (correctionValue (physicalField d s nu X)) 4
      (halfSpaceMeasure.restrict (ball p r))) (𝓝[>] 0) (𝓝 0) := by
  let K := closedBall p 1
  have hf := physicalField_local_memLp d s hg nu hnu X K (isCompact_closedBall p 1)
  have ht := local_l4_tendsto_zero hf (restricted_ball_measure_tendsto K p)
  apply ht.congr'
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono inf_le_left
  filter_upwards [hr] with r hr'
  have hs : ball p r ⊆ K := (ball_subset_ball hr'.le).trans ball_subset_closedBall
  rw [Measure.restrict_restrict_of_subset hs]

/-- Every actual physical carrier field meets any prescribed local L4
threshold on some positive-radius neighborhood of each interior point.
The chosen radius may depend on the field and center. -/
theorem exists_small_interior_ball (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) (p : Point) (hp : p ∈ halfSpace)
    (eta : ℝ≥0∞) (heta : 0 < eta) :
    ∃ r : ℝ, 0 < r ∧ ball p r ⊆ halfSpace ∧
      eLpNorm (correctionValue (physicalField d s nu X)) 4
        (halfSpaceMeasure.restrict (ball p r)) < eta := by
  obtain ⟨r0,hr0,hsub⟩ := Metric.mem_nhds_iff.mp (KWA3SmoothCoreTools.halfSpace_open.mem_nhds hp)
  have ht := physical_ball_l4_tendsto d s hg nu hnu X p
  have he := ht.eventually (gt_mem_nhds heta)
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, r < r0 :=
    (eventually_lt_nhds hr0).filter_mono inf_le_left
  have hall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < r0 ∧
      eLpNorm (correctionValue (physicalField d s nu X)) 4
        (halfSpaceMeasure.restrict (ball p r)) < eta := by
    filter_upwards [self_mem_nhdsWithin,hr,he] with r hpos hlt hnorm
    exact ⟨hpos,hlt,hnorm⟩
  obtain ⟨r,hpos,hlt,hnorm⟩ := hall.exists
  exact ⟨r,hpos,(ball_subset_ball hlt.le).trans hsub,hnorm⟩

end KWA3PhysicalLocalSmallness

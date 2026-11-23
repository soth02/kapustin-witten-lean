import A3EuclideanCoordinates

noncomputable section
namespace KWA3EuclideanPhysicalL4
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3PhysicalLocalL4 KWA3LocalFourthPower
open KWA3EuclideanCoordinates KWA2CoreL4
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

/-- Explicit finite norm cost, on the original measure, for arbitrary fields. -/
theorem euclidean_eLpNorm_bound (f : Point → State) (mu : Measure Point) :
    eLpNorm (euclideanState ∘ f) 4 mu ≤
      ENNReal.ofReal (Real.sqrt 24) * eLpNorm f 4 mu :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (Filter.Eventually.of_forall fun p => euclideanState_norm_bound (f p)) 4

/-- The actual physical field is locally L4 in the Euclidean 24-component
norm, with no change to half-space measure. -/
theorem physical_euclidean_local_memLp (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (K : Set Point) (hK : IsCompact K) :
    MemLp (euclideanState ∘ correctionValue (physicalField d s nu X)) 4
      (halfSpaceMeasure.restrict K) :=
  euclideanState.comp_memLp' (physicalField_local_memLp d s hg nu hnu X K hK)

/-- Actual Euclidean L4 mass is controlled by the proved coordinate mass;
the factor sqrt(24) is explicit and independent of geometry and field. -/
theorem physical_euclidean_ball_bound (d : Data) (s : Amplitude) (nu : ℝ)
    (X : EnergyCarrier nu) (p : Point) (r : ℝ) :
    eLpNorm (euclideanState ∘ correctionValue (physicalField d s nu X)) 4
      (halfSpaceMeasure.restrict (euclideanBall p r)) ≤
      ENNReal.ofReal (Real.sqrt 24) *
        eLpNorm (correctionValue (physicalField d s nu X)) 4
          (halfSpaceMeasure.restrict (ball p r)) := by
  apply (euclidean_eLpNorm_bound _ _).trans
  exact mul_le_mul_left' (eLpNorm_mono_measure _
    (Measure.restrict_mono (euclideanBall_subset_ball p r) le_rfl)) _

theorem restricted_euclidean_ball_measure_tendsto (K : Set Point) (p : Point) :
    Tendsto (fun r : ℝ => (halfSpaceMeasure.restrict K) (euclideanBall p r))
      (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (restricted_ball_measure_tendsto K p) (fun _ => zero_le _)
  intro r
  exact measure_mono (euclideanBall_subset_ball p r)

/-- For each fixed carrier field and center, Euclidean-ball L4 mass tends
to zero. This is neither a uniform height estimate nor a regularity theorem. -/
theorem physical_euclidean_ball_l4_tendsto (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (p : Point) :
    Tendsto (fun r : ℝ =>
      eLpNorm (euclideanState ∘ correctionValue (physicalField d s nu X)) 4
        (halfSpaceMeasure.restrict (euclideanBall p r))) (𝓝[>] 0) (𝓝 0) := by
  let K := closedBall p 1
  have hf := physical_euclidean_local_memLp d s hg nu hnu X K (isCompact_closedBall p 1)
  have ht := local_l4_tendsto_zero hf (restricted_euclidean_ball_measure_tendsto K p)
  apply ht.congr'
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono inf_le_left
  filter_upwards [hr] with r hr'
  have hs : euclideanBall p r ⊆ K := (euclideanBall_subset_ball p r).trans
    ((ball_subset_ball hr'.le).trans ball_subset_closedBall)
  rw [Measure.restrict_restrict_of_subset hs]

/-- The physical Euclidean small-ball entry, with fixed field and center
before the radius. The same halfSpaceMeasure is used throughout. -/
theorem exists_small_euclidean_interior_ball (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (p : Point) (hp : p ∈ halfSpace) (eta : ℝ≥0∞) (heta : 0 < eta) :
    ∃ r : ℝ, 0 < r ∧ euclideanBall p r ⊆ halfSpace ∧
      eLpNorm (euclideanState ∘ correctionValue (physicalField d s nu X)) 4
        (halfSpaceMeasure.restrict (euclideanBall p r)) < eta := by
  obtain ⟨r0,hr0,hsub⟩ := Metric.mem_nhds_iff.mp (KWA3SmoothCoreTools.halfSpace_open.mem_nhds hp)
  have ht := physical_euclidean_ball_l4_tendsto d s hg nu hnu X p
  have he := ht.eventually (gt_mem_nhds heta)
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, r < r0 :=
    (eventually_lt_nhds hr0).filter_mono inf_le_left
  have hall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < r0 ∧
      eLpNorm (euclideanState ∘ correctionValue (physicalField d s nu X)) 4
        (halfSpaceMeasure.restrict (euclideanBall p r)) < eta := by
    filter_upwards [self_mem_nhdsWithin,hr,he] with r hpos hlt hnorm
    exact ⟨hpos,hlt,hnorm⟩
  obtain ⟨r,hpos,hlt,hnorm⟩ := hall.exists
  exact ⟨r,hpos,(euclideanBall_subset_ball p r).trans
    ((ball_subset_ball hlt.le).trans hsub),hnorm⟩

end KWA3EuclideanPhysicalL4

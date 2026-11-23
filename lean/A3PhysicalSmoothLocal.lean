import A3PhysicalWeakConsumer

noncomputable section
namespace KWA3PhysicalSmoothLocal
open KWTargetPerturbation KWTargetEnergy KWTargetApproximation KWRegularityImports
open KWStaticKWAlgebra KWStaticKWReconstruction KWOperatorConjugation
open KWA3PhysicalWeakRows KWA3PhysicalWeakField KWA3SmoothCoreTools KWA3CoreIBP
open MeasureTheory Set Filter
open scoped ContDiff

theorem compact_finite (K : Set Point) (hK : IsCompact K) :
    IsFiniteMeasure (halfSpaceMeasure.restrict K) :=
  isFiniteMeasure_restrict.mpr (ne_of_lt (lt_of_le_of_lt
    (Measure.restrict_apply_le halfSpace K) (hK.measure_lt_top (μ := volume))))

theorem smooth_D_on (f : Point → ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f halfSpace) (i : Fin 4) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (D f i) halfSpace := by
  intro p hp
  have h : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fderiv ℝ f) p :=
    (hf.contDiffAt (halfSpace_open.mem_nhds hp)).fderiv_right (by simp)
  have hh := h.clm_apply (contDiffAt_const (c := coordinateVector i))
  apply ContDiffAt.contDiffWithinAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [halfSpace_open.mem_nhds hp] with q hq
  exact coordDeriv_eq_fderiv_at f q i
    ((hf.contDiffAt (halfSpace_open.mem_nhds hq)).differentiableAt (by simp))

theorem continuous_compact_memLp (f : Point → ℝ)
    (hf : ContinuousOn f halfSpace) (K : Set Point) (hK : IsCompact K)
    (hKH : K ⊆ halfSpace) : MemLp f 2 (halfSpaceMeasure.restrict K) := by
  letI := compact_finite K hK
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKH)
  apply MemLp.of_bound ((hf.mono hKH).aestronglyMeasurable hK.measurableSet) C
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  exact hC p hp

theorem smooth_coefficient_local_memLp (B : Correction) (hB : SmoothCorrection B)
    (K : Set Point) (hK : IsCompact K) (hKH : K ⊆ halfSpace) (a : Slot) :
    MemLp (fun p => coefficient B p a) 2 (halfSpaceMeasure.restrict K) :=
  continuous_compact_memLp _ (coefficient_smooth B hB a).continuousOn K hK hKH

theorem smooth_derivative_local_integrable (B : Correction) (hB : SmoothCorrection B)
    (K : Set Point) (hK : IsCompact K) (hKH : K ⊆ halfSpace) (i : Fin 4) (a : Slot) :
    Integrable (D (fun p => coefficient B p a) i) (halfSpaceMeasure.restrict K) := by
  letI := compact_finite K hK
  exact MemLp.integrable (by norm_num)
    (continuous_compact_memLp _ (smooth_D_on _ (coefficient_smooth B hB a) i).continuousOn K hK hKH)

end KWA3PhysicalSmoothLocal

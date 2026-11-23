import E3HExt146
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! C3 fixture: a nonzero SliceCore witness (a smooth bump in the first 12 slots, centered at
height 1), used for the non-vacuity witness and for the C2 falsity instances. -/

noncomputable section
namespace KWFixture146

open KWTargetPerturbation KWStaticKWAlgebra KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWRegularityImports
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

def c0 : SpatialPoint := ![0, 0, 1]

def φ : ContDiffBump (c0 : SpatialPoint) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

def v0 : SliceCorrection := (fun z => fun _ _ => φ z, 0)

theorem tsupport_φ_sub : tsupport (fun z => φ z) ⊆ spatialH := by
  rw [φ.tsupport_eq]
  intro z hz
  rw [Metric.mem_closedBall, dist_comm] at hz
  have h2 : |z 2 - c0 2| ≤ 1/2 := by
    have := (dist_le_pi_dist c0 z 2).trans hz
    rw [Real.dist_eq, abs_sub_comm] at this
    simpa [φ] using this
  show 0 < z 2
  have : c0 2 = 1 := rfl
  rw [this] at h2
  have := (abs_le.mp h2).1
  linarith

theorem v0_core : SliceCore v0 := by
  have hs : sliceValue v0 = fun z => ((fun _ _ => φ z : Fields), (0 : Fields)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hs]
    refine ContDiff.prodMk ?_ contDiff_const
    exact contDiff_pi.mpr fun _ => contDiff_pi.mpr fun _ => φ.contDiff
  · rw [hs]
    refine (φ.hasCompactSupport).mono ?_
    intro z hz
    by_contra h0
    apply hz
    simp only [Function.nmem_support] at h0
    simp [h0]; rfl
  · rw [hs]
    refine (closure_mono ?_).trans tsupport_φ_sub
    intro z hz
    by_contra h0
    apply hz
    simp only [Function.nmem_support] at h0
    simp [h0]; rfl

/-- C3 witness: the coefficient of slot (0,0,0) is `φ`, positive on the open ball. -/
theorem v0_coeff (z : SpatialPoint) : sliceCoefficient v0 z (0, 0, 0) = φ z := by
  simp [sliceCoefficient, v0]

theorem coreElement_v0_ne : coreElement v0 v0_core ≠ 0 := by
  intro h0
  have hr := realize_coreElement v0 v0_core
  have hz : realize (coreElement v0 v0_core) =ᵐ[spatialMeasure] 0 := by
    rw [h0]
    have := Lp.coeFn_zero (EuclideanSpace ℝ Slot) 2 spatialMeasure
    have hp : hardyPart ((0 : E3) : SliceJetL2) = 0 := by simp
    filter_upwards [this] with z hz
    simp only [realize, hp, hz, Pi.zero_apply, smul_zero]
  have hall : ∀ᵐ z ∂spatialMeasure, φ z = 0 := by
    filter_upwards [hr, hz] with z h1 h2
    have := congrArg (fun x : EuclideanSpace ℝ Slot => x (0, 0, 0)) (h1.symm.trans h2)
    simpa [v0_coeff] using this
  have hball : Metric.ball c0 (1/2) ⊆ {z | φ z ≠ 0} := by
    intro z hz
    exact (φ.pos_of_mem_ball (by simpa [φ] using hz)).ne'
  have hpos : 0 < spatialMeasure (Metric.ball c0 (1/2)) := by
    have hsub : Metric.ball c0 (1/2) ⊆ spatialH := by
      intro z hz
      exact tsupport_φ_sub (subset_tsupport _ ((φ.pos_of_mem_ball (by simpa [φ] using hz)).ne'))
    unfold spatialMeasure
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hsub]
    exact Metric.measure_ball_pos _ _ (by norm_num)
  have h0m : spatialMeasure {z | φ z ≠ 0} = 0 := by
    rw [ae_iff] at hall; simpa using hall
  exact absurd (measure_mono_null hball h0m) hpos.ne'

/-- C3 non-vacuity: the hypothesis shape `BoundOn T C` is inhabited (T = 0, C = 0), and E3 has a
nonzero core element. -/
theorem boundOn_zero_witness : BoundOn (fun _ _ => (0 : KWA3OutputL2.OutputValue)) 0 := by
  refine ⟨le_rfl, fun v hv => ⟨MemLp.zero, ?_⟩⟩
  rw [zero_mul, norm_le_zero_iff]
  exact MemLp.toLp_zero _

/-! ## C2 mutants: each mutated statement is FALSE on an explicit instance -/

/-- Contract mutant (bound hypothesis dropped): extension with bound `C` for every linear `T`
and every `C`.  False at `T = 0`, `C = -1`, on the nonzero core element `v0`. -/
theorem mutant_bound_dropped :
    ¬ (∀ (T : SliceCorrection → SpatialPoint → KWA3OutputL2.OutputValue),
        (∀ v w, SliceCore v → SliceCore w → T (v + w) = T v + T w) →
        (∀ (c : ℝ) v, SliceCore v → T (c • v) = c • T v) → ∀ C : ℝ,
        ∃ H : E3 →L[ℝ] OutL2,
          (∀ v (hv : SliceCore v), (fun z => H (coreElement v hv) z) =ᵐ[spatialMeasure] T v) ∧
          (∀ X : E3, ‖H X‖ ≤ C * ‖X‖)) := by
  intro h
  obtain ⟨H, -, hn⟩ := h (fun _ _ => 0) (fun _ _ _ _ => by funext z; simp) (fun _ _ _ => by funext z; simp) (-1)
  have h1 := hn (coreElement v0 v0_core)
  have h2 := norm_pos_iff.mpr coreElement_v0_ne
  have h3 := norm_nonneg (H (coreElement v0 v0_core))
  linarith

/-- Norm-conjunct mutant: bound `C/2` instead of `C`.  False at `T = 0`... replaced by the
instance `C = -1` with the bound hypothesis kept: then `BoundOn` fails, so we mutate the
conjunct against the identity instance instead: the norm bound `‖H X‖ ≤ (C - 1) * ‖X‖`
for `T = 0`, `C = 0` (where `BoundOn` holds by `boundOn_zero_witness`). -/
theorem mutant_norm_conjunct :
    ¬ (∀ (T : SliceCorrection → SpatialPoint → KWA3OutputL2.OutputValue),
        (∀ v w, SliceCore v → SliceCore w → T (v + w) = T v + T w) →
        (∀ (c : ℝ) v, SliceCore v → T (c • v) = c • T v) → ∀ C : ℝ, BoundOn T C →
        ∃ H : E3 →L[ℝ] OutL2,
          (∀ v (hv : SliceCore v), (fun z => H (coreElement v hv) z) =ᵐ[spatialMeasure] T v) ∧
          (∀ X : E3, ‖H X‖ ≤ (C - 1) * ‖X‖)) := by
  intro h
  obtain ⟨H, -, hn⟩ := h (fun _ _ => 0) (fun _ _ _ _ => by funext z; simp) (fun _ _ _ => by funext z; simp) 0
    boundOn_zero_witness
  have h1 := hn (coreElement v0 v0_core)
  have h2 := norm_pos_iff.mpr coreElement_v0_ne
  have h3 := norm_nonneg (H (coreElement v0 v0_core))
  linarith

/-- Positive template (unmutated), must compile: the generic statement at the same instance. -/
theorem template_positive :
    ∃ H : E3 →L[ℝ] OutL2,
      (∀ v (hv : SliceCore v), (fun z => H (coreElement v hv) z) =ᵐ[spatialMeasure]
        (fun _ => (0 : KWA3OutputL2.OutputValue))) ∧
      (∀ X : E3, ‖H X‖ ≤ 0 * ‖X‖) :=
  extend_of_bound (T := fun _ _ => 0) (fun _ _ _ _ => by funext z; simp) (fun _ _ _ => by funext z; simp)
    boundOn_zero_witness

end KWFixture146

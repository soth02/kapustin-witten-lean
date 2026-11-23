import LocalC0CutoffBounds
import ActualC0RescaleEquation
import PointPickingNorms

/-! Actual cutoff source separated into bounded, L6-forcing and annular-L4
majorants. All fields and derivatives are the literal physical principal rows. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace KWLocalC0LocalizedSource
open KWTargetPerturbation KWA1Operator KWAlignedAugmentedSource KWA2QuadraticAlgebra
open KWLocalC0Cutoff KWHolderCutoffGeometry KWHolderCutoffLocalization KWHolderCutoffSource
open KWHolderCutoffBound KWA3StaticCommutator KWA3CutoffPhysical KWA3HolderRows
open KWA3HeightForcingLp KWA3EuclideanCoordinates KWA3OrdinaryPatchCutoff
open KWActualC0Rescale KWPointPicking
open MeasureTheory Set Metric
open scoped ContDiff

def bodyMajorant (B M K : ℝ) (a : Point) (r : ℝ) : Point → ℝ :=
  (euclideanBall a r).indicator (fun _ => B*(2*M*K+4*‖bilinear‖*K^2))

def forcingMajorant (chi : Point → ℝ) (a : Point) (r : ℝ) (G : Point → Value) : Point → ℝ :=
  fun y => ‖scaledCutoff chi a r y‖ * normalizedBall.indicator (fun z => ‖G z‖) y

def cutoffMajorant (chi : Point → ℝ) (a : Point) (r : ℝ) (U : Correction) : Point → ℝ :=
  fun y => ‖boundedCommutator‖ * ‖cutoffGradient (scaledCutoff chi a r) y‖ *
    normalizedBall.indicator (fun z => ‖euclideanState (correctionValue U z)‖) y

theorem localized_global (chi : Point → ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hs : tsupport chi ⊆ normalizedBall)
    (a : Point) (r : ℝ) (hr : 0 < r) (hball : euclideanBall a r ⊆ normalizedBall)
    (U : Correction) (hU : ContDiffOn ℝ (∞ : WithTop ℕ∞) (correctionValue U) normalizedBall) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue (scalarMultiply (scaledCutoff chi a r) U)) ∧
      HasCompactSupport (correctionValue (scalarMultiply (scaledCutoff chi a r) U)) := by
  exact ⟨localized_smooth normalizedBall normalized_ball_open _ (scaled_smooth chi hc a r)
    ((scaled_support chi hs a r hr).trans hball) U hU,
    localized_compact _ (scaled_compact chi hs a r hr) U⟩

theorem localized_center (chi : Point → ℝ) (ho : ∀ p ∈ KWA3LinearHolder.innerBall, chi p=1)
    (a : Point) (r : ℝ) (hr : 0 < r) (U : Correction) :
    correctionValue (scalarMultiply (scaledCutoff chi a r) U) a = correctionValue U a := by
  have ha : a ∈ euclideanBall a (r/2) := by
    change ‖(WithLp.equiv 2 Point).symm (a-a)‖ < r/2
    simpa using (half_pos hr)
  change scaledCutoff chi a r a • correctionValue U a = _
  rw [scaled_one chi ho a r hr a ha, one_smul]

theorem body_window (B M K : ℝ) (a : Point) (r : ℝ) (y : Point)
    (hy : bodyMajorant B M K a r y ≠ 0) : ‖a-y‖ < r := by
  have hb : y ∈ euclideanBall a r := by
    by_contra hn
    exact hy (indicator_of_not_mem hn _)
  have h := euclideanBall_subset_ball a r hb
  simpa [mem_ball, dist_eq_norm, norm_sub_rev] using h

theorem forcing_window (chi : Point → ℝ) (hs : tsupport chi ⊆ normalizedBall)
    (a : Point) (r : ℝ) (hr : 0 < r) (G : Point → Value) (y : Point)
    (hy : forcingMajorant chi a r G y ≠ 0) : ‖a-y‖ < r := by
  have hc : scaledCutoff chi a r y ≠ 0 := by
    intro hz
    apply hy
    simp [forcingMajorant, hz]
  have hb := scaled_support chi hs a r hr (subset_tsupport _ hc)
  have h := euclideanBall_subset_ball a r hb
  simpa [mem_ball, dist_eq_norm, norm_sub_rev] using h

theorem cutoff_window (chi : Point → ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hs : tsupport chi ⊆ normalizedBall)
    (ho : ∀ p ∈ KWA3LinearHolder.innerBall, chi p=1)
    (a : Point) (r : ℝ) (hr : 0 < r) (U : Correction) (y : Point)
    (hy : cutoffMajorant chi a r U y ≠ 0) : r/4 ≤ ‖a-y‖ ∧ ‖a-y‖ < r := by
  have hd : cutoffGradient (scaledCutoff chi a r) y ≠ 0 := by
    intro hz
    apply hy
    simp [cutoffMajorant, hz]
  obtain ⟨hb,hl⟩ := scaled_gradient_annulus chi hc hs ho a r hr y hd
  refine ⟨?_, ?_⟩
  · simpa [norm_sub_rev] using euclidean_annulus_coordinate_lower a y r hl
  · simpa [mem_ball, dist_eq_norm, norm_sub_rev] using euclideanBall_subset_ball a r hb

theorem localized_source_bound (chi : Point → ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hs : tsupport chi ⊆ normalizedBall)
    (B M K : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hb : ∀ y, ‖chi y‖ ≤ B) (a : Point) (r : ℝ) (hr : 0 < r)
    (hball : euclideanBall a r ⊆ normalizedBall) (U : Correction)
    (hU : ContDiffOn ℝ (∞ : WithTop ℕ∞) (correctionValue U) normalizedBall)
    (G : Point → Value)
    (hD : ∀ y ∈ normalizedBall, ‖physicalLinear 0 U y‖ ≤
      M*‖euclideanState (correctionValue U y)‖ +
        ‖bilinear‖*‖euclideanState (correctionValue U y)‖^2 + ‖G y‖)
    (hval : ∀ y ∈ euclideanBall a r, ‖euclideanState (correctionValue U y)‖ ≤ 2*K)
    (y : Point) :
    ‖physicalLinear 0 (scalarMultiply (scaledCutoff chi a r) U) y‖ ≤
      |bodyMajorant B M K a r y| + |forcingMajorant chi a r G y| +
        |cutoffMajorant chi a r U y| := by
  have hglobal := (localized_global chi hc hs a r hr hball U hU).1
  by_cases hy : y ∈ tsupport (scaledCutoff chi a r)
  · have hyb := scaled_support chi hs a r hr hy
    have hyO := hball hyb
    have hdU := (hU.contDiffAt (normalized_ball_open.mem_nhds hyO)).differentiableAt (by simp)
    rw [physical_product_rule 0 U _ y ((scaled_smooth chi hc a r).differentiable (by simp) y) hdU]
    have hbody : M*‖euclideanState (correctionValue U y)‖ +
        ‖bilinear‖*‖euclideanState (correctionValue U y)‖^2 ≤ 2*M*K+4*‖bilinear‖*K^2 := by
      have hv := hval y hyb
      have hn := norm_nonneg (euclideanState (correctionValue U y))
      have hq := norm_nonneg bilinear
      have hsq : ‖euclideanState (correctionValue U y)‖^2 ≤ (2*K)^2 :=
        pow_le_pow_left₀ hn hv 2
      calc
        _ ≤ M*(2*K)+‖bilinear‖*(2*K)^2 := add_le_add
          (mul_le_mul_of_nonneg_left hv hM) (mul_le_mul_of_nonneg_left hsq hq)
        _ = _ := by ring
    have hC : 0 ≤ 2*M*K+4*‖bilinear‖*K^2 := by positivity
    have hlin : ‖scaledCutoff chi a r y • physicalLinear 0 U y‖ ≤
        B*(2*M*K+4*‖bilinear‖*K^2) + ‖scaledCutoff chi a r y‖*‖G y‖ := by
      rw [norm_smul]
      calc
        _ ≤ ‖scaledCutoff chi a r y‖*((2*M*K+4*‖bilinear‖*K^2)+‖G y‖) :=
          mul_le_mul_of_nonneg_left ((hD y hyO).trans (add_le_add_right hbody _)) (norm_nonneg _)
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add_right
            (mul_le_mul_of_nonneg_right (scaled_value_bound chi B hb a r y) hC) _
    have hcom : ‖commutator (cutoffGradient (scaledCutoff chi a r) y) (U.1 y) (U.2 y)‖ ≤
        ‖boundedCommutator‖*‖cutoffGradient (scaledCutoff chi a r) y‖*
          ‖euclideanState (correctionValue U y)‖ :=
      (commutator_bound (cutoffGradient (scaledCutoff chi a r) y)
        (correctionValue U y)).trans (mul_le_mul_of_nonneg_left
        (state_norm_le_euclidean (correctionValue U y))
        (mul_nonneg (norm_nonneg boundedCommutator)
          (norm_nonneg (cutoffGradient (scaledCutoff chi a r) y))))
    have htot := (norm_add_le _ _).trans (add_le_add hlin hcom)
    have hBC : 0 ≤ B*(2*M*K+4*‖bilinear‖*K^2) := mul_nonneg hB hC
    have hfinal := htot.trans (add_le_add
      (add_le_add (le_of_eq (abs_of_nonneg hBC).symm) (le_abs_self _)) (le_abs_self _))
    simpa only [bodyMajorant, forcingMajorant, cutoffMajorant,
      indicator_of_mem hyb, indicator_of_mem hyO] using hfinal
  · rw [principal_source_zero_outside _ hglobal y
      (fun h => hy (localized_support _ U h)), norm_zero]
    positivity

end KWLocalC0LocalizedSource

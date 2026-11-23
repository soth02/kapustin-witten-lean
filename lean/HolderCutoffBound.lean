import HolderCutoffSource

/-! The localized source bound has its constant fixed before the input field,
its value bound, and its zero-background operator bound. All quantities are
the original physical rows and canonical cutoff derivatives. -/
set_option autoImplicit false
noncomputable section
namespace KWHolderCutoffBound
open KWTargetPerturbation KWA1Operator KWA3StaticCommutator KWA3HolderRows
open KWHolderCutoffGeometry KWHolderCutoffLocalization KWHolderCutoffSource
open KWA3HeightForcingLp KWA3CutoffPhysical KWA3OrdinaryPatchCutoff
open Set
open scoped ContDiff

theorem cutoff_gradient_compact (chi : Point→ℝ)
    (hchi : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hc : HasCompactSupport chi) :
    HasCompactSupport (cutoffGradient chi) := by
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra hn
  exact hp (cutoff_gradient_zero chi hchi p hn)

theorem commutator_bound (g : Point) (v : RowState) :
    ‖commutator g v.1 v.2‖ ≤ ‖boundedCommutator‖*‖g‖*‖v‖ := by
  change ‖boundedCommutator g v‖ ≤ _
  exact ((boundedCommutator g).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (boundedCommutator.le_opNorm g) (norm_nonneg v))

theorem localized_operator_bound (chi : Point→ℝ)
    (hchi : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcompact : HasCompactSupport chi)
    (hsupport : tsupport chi ⊆ normalizedBall) :
    ∃C : ℝ,0≤C ∧ ∀U : Correction,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (correctionValue U) normalizedBall →
      ∀A F : ℝ,0≤A →0≤F →
      (∀p∈normalizedBall,‖correctionValue U p‖≤A) →
      (∀p∈normalizedBall,‖physicalLinear 0 U p‖≤F) →
      ∀p : Point,‖physicalLinear 0 (scalarMultiply chi U) p‖≤C*(A+F) := by
  obtain ⟨B,hB⟩ := hchi.continuous.bounded_above_of_compact_support hcompact
  obtain ⟨J,hJ⟩ := (cutoff_gradient_smooth chi hchi).continuous.bounded_above_of_compact_support
    (cutoff_gradient_compact chi hchi hcompact)
  have hBn : 0≤B := (norm_nonneg (chi 0)).trans (hB 0)
  have hJn : 0≤J := (norm_nonneg (cutoffGradient chi 0)).trans (hJ 0)
  let Q : ℝ := ‖boundedCommutator‖*J
  have hQ : 0≤Q := mul_nonneg (norm_nonneg boundedCommutator) hJn
  refine ⟨B+Q,add_nonneg hBn hQ,?_⟩
  intro U hU A F hA hF hval hsource p
  have hG := localized_smooth normalizedBall normalized_ball_open chi hchi hsupport U hU
  by_cases hp : p∈tsupport chi
  · have hpO := hsupport hp
    have hdU := (hU.contDiffAt (normalized_ball_open.mem_nhds hpO)).differentiableAt (by simp)
    rw [physical_product_rule 0 U chi p (hchi.differentiable (by simp) p) hdU]
    have hc : ‖commutator (cutoffGradient chi p) (U.1 p) (U.2 p)‖≤Q*A := by
      calc
        _ ≤ ‖boundedCommutator‖*‖cutoffGradient chi p‖*‖correctionValue U p‖ :=
          commutator_bound _ _
        _ ≤ (‖boundedCommutator‖*J)*A := mul_le_mul
          (mul_le_mul_of_nonneg_left (hJ p) (norm_nonneg boundedCommutator)) (hval p hpO)
          (norm_nonneg _) (mul_nonneg (norm_nonneg boundedCommutator) hJn)
        _ = _ := rfl
    calc
      _ ≤ ‖chi p • physicalLinear 0 U p‖+
          ‖commutator (cutoffGradient chi p) (U.1 p) (U.2 p)‖ := norm_add_le _ _
      _ ≤ B*F+Q*A := add_le_add (by
          rw [norm_smul]
          exact mul_le_mul (hB p) (hsource p hpO) (norm_nonneg _) hBn) hc
      _ ≤ (B+Q)*(A+F) := by nlinarith [mul_nonneg hBn hA,mul_nonneg hQ hF]
  · rw [principal_source_zero_outside (scalarMultiply chi U) hG p
      (fun hg=>hp (localized_support chi U hg)),norm_zero]
    exact mul_nonneg (add_nonneg hBn hQ) (add_nonneg hA hF)

end KWHolderCutoffBound

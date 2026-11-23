import Transport917
set_option autoImplicit false
noncomputable section
namespace KerRealP7InteriorGradient915
open KWA3StaticSlices
open scoped BigOperators ContDiff

theorem scalar_interior_gradient908 :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : SpatialPoint) (R K L : ℝ)
      (b : SpatialPoint → ℝ), 0 < R → 0 ≤ K → 0 ≤ L →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) b (ball908 c R) →
      (∀ p ∈ ball908 c R, ∀ q ∈ ball908 c R, |b p-b q| ≤ K) →
      (∀ z ∈ ball908 c R, |lap908 b z| ≤ L) →
      ∀ z ∈ ball908 c (R/2),
        Real.sqrt (gradSq908 b z) ≤ C * (K/R + R*L) := by
  refine ⟨6, by norm_num, ?_⟩
  intro c R K L b hR hK hL hb hosc hlap z hz
  have hr : 0 < R/2 := by positivity
  have hcontain := closedBall_transport hR hz
  have hzouter : z ∈ ball908 c R := by
    have h := hcontain (by simp : (0 : E) ∈ Metric.closedBall 0 1)
    simpa only [Set.mem_preimage, transport_zero] using h
  have hdata : KWP7Ball459.BallData (pulled b z (R/2)) 0 1 K ((R/2)^2 * L) := by
    refine ⟨transport z (R/2) ⁻¹' ball908 c R,
      (isOpen_ball908 c R).preimage (transport_contDiff z (R/2)).continuous,
      hcontain, (contDiffOn_infty.mp (pulled_contDiffOn hb)) 2, hK,
      mul_nonneg (sq_nonneg _) hL, ?_, ?_⟩
    · intro x hx
      exact hosc _ (hcontain hx) z hzouter
    · intro x hx
      rw [pulled_lap hb (hcontain hx), abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hlap _ (hcontain hx)) (sq_nonneg _)
  have h := KWP7Ball685.p7Ball_r1 (pulled b z (R/2)) K ((R/2)^2 * L) hdata
  rw [pulled_norm hr.le ((hb.contDiffAt ((isOpen_ball908 c R).mem_nhds hzouter)).differentiableAt (by simp))] at h
  apply (mul_le_mul_left hR).mp
  have he : R * (6 * (K / R + R * L)) = 6*K + 6*R^2*L := by
    field_simp
    <;> ring
  rw [he]
  have hn : 0 ≤ R^2 * L := mul_nonneg (sq_nonneg _) hL
  nlinarith

end KerRealP7InteriorGradient915

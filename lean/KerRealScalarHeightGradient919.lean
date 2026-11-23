import KerRealLocalLogOscillation911
import KerRealLaplacianConsumer912
import KerRealP7InteriorGradient915
set_option autoImplicit false
noncomputable section
namespace KerRealScalarHeightGradient919
open KWA3StaticSlices KWA3SliceCore KWSequential713 KWJoinObjects796
open KerRealP7InteriorGradient915
open KerRealScalarLocalLaplacian912 (scalarOnSlice)
open scoped ContDiff

/-- The elementary logarithmic conversion has no PDE or regularity premise. -/
theorem log_error_of_comparison (u M P : ℝ) (hP : 0 < P)
    (hl : Real.exp (-M) * P ≤ Real.exp u)
    (hu : Real.exp u ≤ Real.exp M * P) : |u - Real.log P| ≤ M := by
  have hl' := Real.log_le_log (mul_pos (Real.exp_pos _) hP) hl
  have hu' := Real.log_le_log (Real.exp_pos _) hu
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hP),
    Real.log_exp, Real.log_exp] at hl'
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hP),
    Real.log_exp, Real.log_exp] at hu'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Both logarithmic comparisons use the very same original weight witness. -/
theorem scalar_log_error (d : KWTargetApproximation.Data) (M : ℝ)
    (hM : WeightBound d.a M (weight d)) :
    ∀ z ∈ spatialH,
      |scalarOnSlice d z - Real.log
        (z 2 * strandRadius d.a z * strandRadius (-d.a) z)| ≤ M := by
  intro z hz
  have hr := KerRealLocalLogOscillation911.strand_pos d.a z hz
  have hr' := KerRealLocalLogOscillation911.strand_pos (-d.a) z hz
  apply log_error_of_comparison _ _ _ (mul_pos (mul_pos hz hr) hr')
  · simpa only [weight, scalarOnSlice, mul_assoc] using (hM.2.2 z hz).1
  · simpa only [weight, scalarOnSlice, mul_assoc] using (hM.2.2 z hz).2

/-- Composition with the actual tuple coordinates, restricted to the positive ball. -/
theorem scalar_smooth_ball (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarData d) (c : SpatialPoint) (hc : c ∈ spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (scalarOnSlice d) (ball908 c (c 2/2)) := by
  have ht : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => (z 0, z 1, z 2)) :=
    (contDiff_apply ℝ ℝ (0 : Fin 3)).prodMk
      ((contDiff_apply ℝ ℝ (1 : Fin 3)).prodMk (contDiff_apply ℝ ℝ (2 : Fin 3)))
  exact hs.1.comp ht.contDiffOn (fun z hz => by
    exact KerRealLocalLogOscillation911.ball_positive_height c z hc hz)

/-- The scale calculation retains both radius factors. -/
theorem height_scale (A K E s : ℝ) (hs : 0 < s) :
    A * (K/(s/2) + (s/2)*(4*E/s^2)) = A*(2*K+2*E)/s := by
  field_simp
  ring

theorem scalar_height_gradient908
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d) :
    ∃ C : ℝ, 0 < C ∧ ∀ c ∈ spatialH, ∀ z ∈ ball908 c (c 2/4),
      Real.sqrt (gradSq908 (KerRealScalarLocalLaplacian912.scalarOnSlice d) z) ≤ C / c 2 := by
  obtain ⟨M, hM, hlap⟩ := KerRealLaplacianConsumer912.original_s2_consumer d hs
  obtain ⟨A, hA, hgrad⟩ := scalar_interior_gradient908
  let K : ℝ := 2*M + 3*Real.log 3
  let E : ℝ := Real.exp (2*M)
  have hK : 0 ≤ K := by
    have hl : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    dsimp [K]
    linarith [hM.1]
  have hE : 0 < E := Real.exp_pos _
  refine ⟨A*(2*K+2*E), mul_pos hA (by positivity), ?_⟩
  intro c hc z hz
  have hc0 : 0 < c 2 := hc
  have hosc := KerRealLocalLogOscillation911.local_log_oscillation d.a M
    (scalarOnSlice d) hM.1 (scalar_log_error d M hM) c hc
  have h := hgrad c (c 2/2) K (4*E/(c 2)^2) (scalarOnSlice d)
    (by positivity) hK (by positivity) (scalar_smooth_ball d hs c hc)
    hosc (hlap c hc) z (by rwa [show (c 2/2)/2 = c 2/4 by ring])
  rw [height_scale A K E (c 2) hc0] at h
  exact h
end KerRealScalarHeightGradient919

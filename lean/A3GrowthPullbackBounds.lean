import A3GrowthCalculus
import A3OrdinaryTraceRate
import SmallBendGeometry

noncomputable section
namespace KWA3GrowthPullbackBounds
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary Set
open KWA3GrowthCalculus KWA3OrdinaryTraceRate
open scoped ContDiff

/-- The actual Jacobian, rather than just point evaluation or an orthogonal
frame, controls a pulled-back one-form in the existing finite sup norm. -/
theorem oneFormPullback_norm (F : Point → Point) (A : Field) (p : Point) :
    ‖oneFormPullback F A p‖ ≤ 4*‖fderiv ℝ F p‖*‖A (F p)‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  have he (j : Fin 4) : ‖(fderiv ℝ F p (coordinateVector i)) j‖ ≤ ‖fderiv ℝ F p‖ := by
    calc
      _ ≤ ‖fderiv ℝ F p (coordinateVector i)‖ := norm_le_pi_norm _ _
      _ ≤ ‖fderiv ℝ F p‖*‖coordinateVector i‖ := (fderiv ℝ F p).le_opNorm _
      _ = ‖fderiv ℝ F p‖ := by simp [coordinateVector,Pi.norm_single]
  change ‖∑ j : Fin 4, _‖ ≤ _
  calc
    _ ≤ ∑ j : Fin 4, ‖(fderiv ℝ F p (coordinateVector i)) j * A (F p) j k‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 4, ‖fderiv ℝ F p‖*‖A (F p)‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (he j)
        ((norm_le_pi_norm (A (F p) j) k).trans (norm_le_pi_norm (A (F p)) j))
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem tangentialRead_norm (d : Data) (s : Amplitude) (A : Field)
    (q : BoundaryPoint) (y : ℝ) :
    ‖tangentialRead d s A q y‖ ≤
      4*‖fderiv ℝ (collarMap d s) (extendPoint q y)‖*
        ‖A (extendPoint (psi d s q) y)‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact (norm_le_pi_norm (oneFormPullback (collarMap d s) A (extendPoint q y)) i.castSucc).trans
    (oneFormPullback_norm (collarMap d s) A (extendPoint q y))

/-- Compactness bounds the actual collar derivative uniformly down to height
zero. No requested operator/Jacobian bound is supplied as a premise. -/
theorem compact_collar_derivative (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set BoundaryPoint) (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ K, ∀ y ∈ Icc (0:ℝ) 1,
      ‖fderiv ℝ (collarMap d s) (extendPoint q y)‖ ≤ M := by
  have hc : Continuous (fun z : BoundaryPoint × ℝ => extendPoint z.1 z.2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun z : BoundaryPoint × ℝ => z.1 0)
      exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun z : BoundaryPoint × ℝ => z.1 1)
      exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun z : BoundaryPoint × ℝ => z.1 2)
      exact (continuous_apply 2).comp continuous_fst
    · exact continuous_snd
  have hd := hg.2.2.1.continuous_fderiv (by simp)
  obtain ⟨M,hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn (hd.comp hc).continuousOn
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro q hq y hy
  exact (hM (q,y) ⟨hq,hy⟩).trans (le_max_right _ _)

end KWA3GrowthPullbackBounds

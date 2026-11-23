import A3BoundaryDecayControl

noncomputable section
namespace KWA3BoundaryDecayOrdinaryFrames
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWStaticKWAlgebra
open KWA3EuclideanCoordinates

theorem orthogonal_entry_bound (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : Q.transpose * Q = 1) (i a : Fin 4) : |Q i a| ≤ 1 := by
  have he := congrFun (congrFun hQ a) a
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] at he
  have hsingle : (Q i a)^2 ≤ ∑ j : Fin 4, (Q j a)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (Q j a)) (Finset.mem_univ i)
  have he' : ∑ j : Fin 4, (Q j a)^2 = 1 := by simpa only [pow_two] using he
  rw [he'] at hsingle
  exact (abs_le.mpr ⟨by nlinarith,by nlinarith⟩)

theorem frameRead_bound (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : ∀ i a, |Q i a| ≤ 1) (A : Field) (p : Point) :
    ‖frameRead Q A p‖ ≤ 4 * ‖A p‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  calc
    _ ≤ ∑ i : Fin 4, ‖Q i a * A p i k‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖A p‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hQ i a) (norm_nonneg _)).trans
        (by simpa using (norm_le_pi_norm (A p i) k).trans (norm_le_pi_norm (A p) i))
    _ = 4 * ‖A p‖ := by simp

theorem correction_fst_le_euclidean (v : Correction) (p : Point) :
    ‖v.1 p‖ ≤ ‖euclideanState (correctionValue v p)‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  exact PiLp.norm_apply_le (euclideanState (correctionValue v p)) (true,i,k)

theorem correction_snd_le_euclidean (v : Correction) (p : Point) :
    ‖v.2 p‖ ≤ ‖euclideanState (correctionValue v p)‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  exact PiLp.norm_apply_le (euclideanState (correctionValue v p)) (false,i,k)

end KWA3BoundaryDecayOrdinaryFrames

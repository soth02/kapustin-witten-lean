import Calculus505
set_option autoImplicit false
noncomputable section
namespace KWE2505
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499
open scoped ContDiff Topology

theorem contDiff_succ_localCH {k : ℕ} {f : Point → ℝ}
    (hf : ContDiffOn ℝ (k+1) f scalarHalfSpace) : LocalCH k f := by
  intro a r hr hH
  refine ⟨(hf.of_le (by exact_mod_cast Nat.le_succ k)).mono hH, ?_⟩
  intro j hj
  have hle : (j+1 : ℕ) ≤ k+1 := by omega
  have hlt : (j : WithTop ℕ∞) < (k+1 : ℕ) := by exact_mod_cast (show j < k+1 by omega)
  have hc := (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hle) isOpen_scalarHalfSpace.uniqueDiffOn).mono hH
  obtain ⟨C,hC⟩ := (ball_compact a hr.le).exists_bound_of_continuousOn hc
  have hL : ∀ p ∈ eClosedBall a r, ∀ q ∈ eClosedBall a r,
      ‖iteratedFDerivWithin ℝ j f scalarHalfSpace p - iteratedFDerivWithin ℝ j f scalarHalfSpace q‖ ≤ max C 0 * ‖p-q‖ := by
    intro p hp q hq
    apply (ball_convex a r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ hq hp
    · intro x hx
      exact (hf.differentiableOn_iteratedFDerivWithin hlt isOpen_scalarHalfSpace.uniqueDiffOn x (hH hx)).differentiableAt (isOpen_scalarHalfSpace.mem_nhds (hH hx))
    · intro x hx
      rw [← fderivWithin_of_isOpen isOpen_scalarHalfSpace (hH hx), norm_fderivWithin_iteratedFDerivWithin]
      exact (hC x hx).trans (le_max_left _ _)
  refine ⟨max C 0 * max (6*r) 1, mul_nonneg (le_max_right _ _) (le_trans (by norm_num : (0:ℝ) ≤ 1) (le_max_right _ _)), ?_⟩
  intro p hp q hq
  have hb := bounded_quarter (Real.sqrt_nonneg (sqDist p q)) (ball_edist_bound a hr.le hp hq)
  have h := (hL p hp q hq).trans (mul_le_mul_of_nonneg_left ((norm_sub_le_edist p q).trans hb) (le_max_right C 0))
  have he : ∀ x ∈ eClosedBall a r, iteratedFDerivWithin ℝ j f scalarHalfSpace x = iteratedFDeriv ℝ j f x := by
    intro x hx
    exact iteratedFDerivWithin_eq_iteratedFDeriv isOpen_scalarHalfSpace.uniqueDiffOn
      ((hf.of_le (by exact_mod_cast (show j ≤ k+1 by omega))).contDiffAt (isOpen_scalarHalfSpace.mem_nhds (hH hx))) (hH hx)
  simpa only [he p hp, he q hq, mul_assoc] using h

theorem smooth_localCH {f : Point → ℝ}
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f scalarHalfSpace) (k : ℕ) : LocalCH k f :=
  contDiff_succ_localCH (hf.of_le (by exact_mod_cast le_top (a := (k+1 : ℕ∞))))

theorem rhs_gain_one {k : ℕ} {u : Point → ℝ}
    (hQ : ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace)
    (hu : LocalCH (k+1) u) : LocalCH k (rhs u) := by
  apply contDiff_succ_localCH
  exact (hQ.of_le (by exact_mod_cast le_top (a := (k+1 : ℕ∞)))).neg.mul
    ((contDiffOn_const.mul (localCH_contDiffOn hu)).exp)
end KWE2505

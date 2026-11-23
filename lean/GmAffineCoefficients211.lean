import GmFiveRowBounds211
open scoped BigOperators
open GmOffDiagSym159 GmAffineEntrySumNorm1301
set_option autoImplicit false
namespace GmActualFiveRows211
theorem N_sum (F : Fin 3 → Mat) : N (∑ k, F k) ≤ ∑ k, N (F k) := by
  simp only [Fin.sum_univ_three]
  exact (N_add _ _).trans (add_le_add_right (N_add _ _) _)

noncomputable def hCurve (ξ : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) : Mat :=
  (-Complex.I) • ∑ k : Fin 3, ((ξ k + if k=j then t else 0 : ℝ) : ℂ) • Jc k

theorem hCurve_affine (ξ : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    hCurve ξ j t = hCurve ξ j 0 + (t : ℂ) • ((-Complex.I) • Jc j) := by
  have hd : (∑ k : Fin 3, ((if k=j then t else 0 : ℝ) : ℂ) • Jc k) =
      (t : ℂ) • Jc j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  simp only [hCurve, Complex.ofReal_add, add_smul, Finset.sum_add_distrib, smul_add]
  rw [hd]
  simp only [ite_self, add_zero, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero,
    add_zero, smul_zero, smul_smul]
  rw [mul_comm (-Complex.I) (t : ℂ)]

theorem hCurve_bound (ξ : Fin 3 → ℝ) (j : Fin 3) :
    N (hCurve ξ j 0) ≤ GmActualOrderedBlock207.radius ξ * (∑ k : Fin 3, N (Jc k)) := by
  simp only [hCurve, ite_self, add_zero, N_smul, norm_neg, Complex.norm_I, one_mul]
  apply (N_sum _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [N_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (GmActualOrderedBlock207.coordinate_bound ξ k) (N_nonneg _)

theorem Jc_bound (j : Fin 3) : N (Jc j) ≤ ∑ k : Fin 3, N (Jc k) := by
  exact Finset.single_le_sum (fun k _ => N_nonneg _) (Finset.mem_univ j)
end GmActualFiveRows211

import ModelFieldDeriv722
import BochnerModel721
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false
noncomputable section
namespace KWXBoundModel724
open KWKerRealSourceBindCore717 KWKerRealDomain722 KWModelFieldDeriv722

-- The exact target telescope elaborates without a placeholder.
example (h : ∀ (q : Space), 0 < q 2 → ‖KWBochnerModel721.Xop q‖ ≤ 576 / (q 2)^2)
    (q : Space) (hq : 0 < q 2) : ‖KWBochnerModel721.Xop q‖ ≤ 576 / (q 2)^2 := h q hq

theorem matrix_action (q : Space) (v : V) (r : Fin 8 × Fin 3) :
    KWBochnerModel721.Xop q v r = ∑ c, Xmatrix q r c * v c := by
  rfl

set_option maxHeartbeats 800000 in
theorem norm_from_entries (q : Space) (M : ℝ) (hM : 0 ≤ M)
    (he : ∀ r c, |Xmatrix q r c| ≤ M) :
    ‖KWBochnerModel721.Xop q‖ ≤ 24 * M := by
  apply (KWBochnerModel721.Xop q).opNorm_le_bound (by positivity)
  intro v
  have hr (r : Fin 8 × Fin 3) : (KWBochnerModel721.Xop q v r)^2 ≤
      (24 * M^2) * ‖v‖^2 := by
    rw [matrix_action]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun c => Xmatrix q r c) (fun c => v c)
    simp only [Finset.mem_univ, Finset.sum_const_zero, Finset.sum_const,
      Finset.sum_attach] at hcs
    have hs : (∑ c, (Xmatrix q r c)^2) ≤ 24 * M^2 := by
      calc
        _ ≤ ∑ _c : Fin 8 × Fin 3, M^2 := Finset.sum_le_sum (fun c _ => by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).2 (he r c))
        _ = _ := by norm_num
    have hv : (∑ c : Fin 8 × Fin 3, (v c)^2) = ‖v‖^2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 8 × Fin 3 => ℝ) v).symm
    rw [hv] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  have ht := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset (Fin 8 × Fin 3))) => hr r)
  have hv : (∑ r : Fin 8 × Fin 3, (KWBochnerModel721.Xop q v r)^2) =
      ‖KWBochnerModel721.Xop q v‖^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 8 × Fin 3 => ℝ) (KWBochnerModel721.Xop q v)).symm
  rw [hv] at ht
  norm_num at ht
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hM) (norm_nonneg v))).mp
  convert ht using 1 <;> ring

end KWXBoundModel724

import Seam272
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Data.Real.Sqrt
open scoped BigOperators
open KWTargetPerturbation
set_option autoImplicit false
namespace GmLiftRTZero271

/-- Helper (planner proof hint): the representative of `x` in `(-3, 3]` modulo `6` vanishes
iff `x ∈ 6ℤ`, via `toIocMod_eq_iff` with `c = 0`. -/
theorem toIocMod_six_eq_zero_iff271 (h6 : (0 : ℝ) < 6) (x : ℝ) :
    toIocMod h6 (-3) x = 0 ↔ ∃ k : ℤ, x = 6 * (k : ℝ) := by
  rw [toIocMod_eq_iff]
  constructor
  · rintro ⟨_, z, hz⟩
    exact ⟨z, by rw [hz, zsmul_eq_mul, zero_add, mul_comm]⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨by norm_num, by norm_num⟩, k, ?_⟩
    rw [hk, zsmul_eq_mul, zero_add, mul_comm]

theorem rT_ne_zero_iff271 (h6 : (0 : ℝ) < 6) (rT : Point → Point → ℝ)
    (hrT : ∀ p q : Point, rT p q = Real.sqrt ((∑ j : Fin 3,
      |toIocMod h6 (-3) (p j.castSucc - q j.castSucc)| ^ 2) + (p 3 - q 3) ^ 2))
    (p q : Point) :
    rT p q ≠ 0 ↔
      (∃ j : Fin 3, ¬ ∃ k : ℤ, p j.castSucc - q j.castSucc = 6 * (k : ℝ)) ∨ p 3 ≠ q 3 := by
  have hterm : ∀ j : Fin 3,
      0 ≤ |toIocMod h6 (-3) (p j.castSucc - q j.castSucc)| ^ 2 := fun j => sq_nonneg _
  have hsum : 0 ≤ ∑ j : Fin 3, |toIocMod h6 (-3) (p j.castSucc - q j.castSucc)| ^ 2 :=
    Finset.sum_nonneg (fun j _ => hterm j)
  have hlast : 0 ≤ (p 3 - q 3) ^ 2 := sq_nonneg _
  have hzero : rT p q = 0 ↔
      (∀ j : Fin 3, ∃ k : ℤ, p j.castSucc - q j.castSucc = 6 * (k : ℝ)) ∧ p 3 = q 3 := by
    rw [hrT, Real.sqrt_eq_zero', (add_nonneg hsum hlast).le_iff_eq,
      add_eq_zero_iff_of_nonneg hsum hlast,
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm j)]
    simp only [Finset.mem_univ, true_implies, pow_eq_zero_iff two_ne_zero, abs_eq_zero,
      sub_eq_zero, toIocMod_six_eq_zero_iff271]
  rw [Ne, hzero, not_and_or, not_forall]

end GmLiftRTZero271

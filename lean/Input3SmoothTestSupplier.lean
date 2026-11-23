import Input3SmoothTestDecay
import Input3SmoothTestHeight

set_option autoImplicit false
open Set Input3PeriodicCubeFTC
open scoped ContDiff BigOperators
namespace Input3SmoothPeriodicTests

/-- The actual mode profiles and their classical height derivatives share
an arbitrary polynomial majorant on a fixed compact height interval. -/
theorem uniform_profiles (F : Family) (hF : ContDiff ℝ ∞ F)
    (hP : ∀ y, Periodic (fun x => F (y,x))) (a b : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ Icc a b, ∀ n : Lattice,
      ‖coefficient (fun x => F (y,x)) n‖ ≤ C / (weight n)^N ∧
      ‖deriv (fun z => coefficient (fun x => F (z,x)) n) y‖ ≤ C / (weight n)^N := by
  obtain ⟨A,hA,ha⟩ := uniform_weighted F hF hP a b N
  obtain ⟨B,_,hb⟩ := uniform_weighted (heightDerivative F) (smooth_height hF)
    (periodic_height hF hP) a b N
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro y hy n
  have hw : 0 < (weight n)^N := pow_pos (weight_pos n) _
  rw [(coefficient_hasDerivAt F hF n y).deriv]
  constructor <;> apply (le_div_iff₀ hw).mpr <;> rw [mul_comm]
  · exact (ha y hy n).trans (le_max_left _ _)
  · exact (hb y hy n).trans (le_max_right _ _)

theorem coefficient_endpoint (F : Family) (y : ℝ) (hy : ∀ x, F (y,x) = 0) (n : Lattice) :
    coefficient (fun x => F (y,x)) n = 0 := by simp [coefficient,hy]

end Input3SmoothPeriodicTests

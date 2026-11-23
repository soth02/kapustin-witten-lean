import Input3SmoothTestSupplier
import Input3InfiniteProfiles
import Input3HRWeights

set_option autoImplicit false
open Set Input3PeriodicCubeFTC
open scoped ContDiff
namespace Input3SmoothPeriodicTests

/-- The infinite Green identity's complete Test structure, supplied by an
arbitrary smooth periodic physical test that vanishes at its two height endpoints. -/
theorem test (F : Family) (hF : ContDiff ℝ ∞ F)
    (hP : ∀ y, Periodic (fun x => F (y,x))) (a b : ℝ)
    (ha : ∀ x, F (a,x) = 0) (hb : ∀ x, F (b,x) = 0) :
    ∃ A, Input3InfiniteGreen.Test a b (fun n y => coefficient (fun r => F (y,r)) n) A := by
  obtain ⟨C,hC,h⟩ := uniform_profiles F hF hP a b 6
  let A (n : Lattice) := (2*C) / (weight n)^6
  refine ⟨A,⟨coefficient_contDiff_one F hF, coefficient_endpoint F a ha, coefficient_endpoint F b hb,
    fun n => div_nonneg (by positivity) (pow_nonneg (weight_pos n).le _), ?_, ?_⟩⟩
  · refine (Input3HRWeights.weight_summable.mul_left (2*C)).congr (fun n => ?_)
    change 2*C * weight n ^ (-5:ℤ) = weight n * ((2*C) / weight n ^ 6)
    rw [show (-5 : ℤ) = -(5:ℕ) by decide,zpow_neg,zpow_natCast]
    field_simp [(weight_pos n).ne']
    ring
  · intro n y hy
    have hh := add_le_add (h y hy n).1 (h y hy n).2
    calc
      _ ≤ _ := hh
      _ = A n := by unfold A; ring

end Input3SmoothPeriodicTests

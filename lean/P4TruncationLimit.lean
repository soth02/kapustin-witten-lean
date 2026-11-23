import P4TruncationDefs
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace KWP4Truncation
open Filter
open scoped Topology

theorem theta_complement (L : ℝ) (hL : 0 < L) (z : E) :
    theta L z = ‖z‖^2 - (‖z‖^2)^2 / (L^2 + ‖z‖^2) := by
  unfold theta
  field_simp
  ring_nf

/-- Removing the actual truncation recovers the p=4 weight pointwise. -/
theorem theta_nat_tendsto (z : E) :
    Tendsto (fun n : ℕ => theta ((n : ℝ) + 1) z) atTop (𝓝 (‖z‖^2)) := by
  have hd : Tendsto (fun n : ℕ => ((n : ℝ) + 1)^2 + ‖z‖^2) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [sq_nonneg (n : ℝ), sq_nonneg ‖z‖]
  have hi := tendsto_inv_atTop_zero.comp hd
  have hz : Tendsto (fun n : ℕ => (‖z‖^2)^2 / (((n : ℝ) + 1)^2 + ‖z‖^2))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul ((‖z‖^2)^2)
  have ht := (tendsto_const_nhds (x := ‖z‖^2) (f := (atTop : Filter ℕ))).sub hz
  convert ht using 1
  · funext n
    exact theta_complement _ (by positivity) z
  · simp

theorem H_sq_nat_tendsto (z : E) :
    Tendsto (fun n : ℕ => H ((n : ℝ) + 1) z ^ 2) atTop (𝓝 (‖z‖^4)) := by
  have ht := (theta_nat_tendsto z).const_mul (‖z‖^2)
  convert ht using 1
  · funext n
    exact H_sq _ (by positivity) z
  · ring_nf

theorem H_fourth_nat_tendsto (z : E) :
    Tendsto (fun n : ℕ => H ((n : ℝ) + 1) z ^ 4) atTop (𝓝 (‖z‖^8)) := by
  convert (H_sq_nat_tendsto z).pow 2 using 1 <;> simp only [← pow_mul]

end KWP4Truncation

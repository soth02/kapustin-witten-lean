import P8TruncationDefs
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace KWP8Truncation
open Filter
open scoped Topology

theorem theta_complement (L : ℝ) (hL : 0 < L) (z : E) :
    theta L z = ‖z‖^6 - (‖z‖^6)^2 / (L^6 + ‖z‖^6) := by
  rw [theta_eq]
  field_simp
  ring_nf

theorem theta_nat_tendsto (z : E) :
    Tendsto (fun n : ℕ => theta ((n : ℝ) + 1) z) atTop (𝓝 (‖z‖^6)) := by
  have hd : Tendsto (fun n : ℕ => ((n : ℝ) + 1)^6 + ‖z‖^6) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow : (n : ℝ) + 1 ≤ ((n : ℝ)+1)^6 := by
      exact le_self_pow₀ (by linarith) (by norm_num)
    exact le_trans (by linarith) (le_trans hpow (le_add_of_nonneg_right (by positivity)))
  have hi := tendsto_inv_atTop_zero.comp hd
  have hz : Tendsto (fun n : ℕ => (‖z‖^6)^2 / (((n : ℝ) + 1)^6 + ‖z‖^6))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul ((‖z‖^6)^2)
  have ht := (tendsto_const_nhds (x := ‖z‖^6) (f := (atTop : Filter ℕ))).sub hz
  convert ht using 1
  · funext n
    exact theta_complement _ (by positivity) z
  · simp

theorem H_sq_nat_tendsto (z : E) :
    Tendsto (fun n : ℕ => H ((n : ℝ) + 1) z ^ 2) atTop (𝓝 (‖z‖^8)) := by
  have ht := (theta_nat_tendsto z).const_mul (‖z‖^2)
  convert ht using 1
  · funext n
    exact H_sq _ (by positivity) z
  · ring_nf

theorem H_fourth_nat_tendsto (z : E) :
    Tendsto (fun n : ℕ => H ((n : ℝ) + 1) z ^ 4) atTop (𝓝 (‖z‖^16)) := by
  convert (H_sq_nat_tendsto z).pow 2 using 1 <;> simp only [← pow_mul]

theorem H_nat_tendsto (z : E) :
    Tendsto (fun n : ℕ => H ((n : ℝ) + 1) z) atTop (𝓝 (‖z‖^4)) := by
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp (H_sq_nat_tendsto z)
  have hz : Real.sqrt (‖z‖^8) = ‖z‖^4 := by
    rw [show ‖z‖^8 = (‖z‖^4)^2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hn (n : ℕ) : Real.sqrt (H ((n:ℝ)+1) z ^ 2) = H ((n:ℝ)+1) z :=
    Real.sqrt_sq (H_nonneg _ (by positivity) z)
  simpa only [Function.comp_def, hn, hz] using ht

end KWP8Truncation

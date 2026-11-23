import Dominated371

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace KWExh371
open KWSzaHtail258 KWSeamm280

theorem cutoff_error_bound (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) (z : CValue) :
    ‖c • z - z‖ ≤ ‖z‖ := by
  have he : c • z - z = (c - 1) • z := by simp only [sub_smul, one_smul]
  rw [he, norm_smul, Real.norm_eq_abs]
  have hab : |c - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hab (norm_nonneg z)

theorem cutoff_L2_limit (χ : ℕ → X3 → ℝ)
    (hχ01 : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hχ1 : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (u : Carrier muX) (a : ℕ → Carrier muX)
    (ha : ∀ n, (a n : X3 → CValue) =ᵐ[muX] fun x => χ n x • u x) :
    Tendsto a atTop (𝓝 u) := by
  apply dominated_L2 a u (fun x => ‖u x‖) (Lp.memLp u).norm
  · intro n
    filter_upwards [ha n] with x hx
    rw [hx]
    exact cutoff_error_bound (χ n x) (hχ01 n x) (u x)
  · filter_upwards [ae_all_iff.mpr ha] with x hx
    have he : (fun n => a n x - u x) = (fun n => χ n x • u x - u x) :=
      funext fun n => congrArg (fun z => z - u x) (hx n)
    rw [he]
    have hz : Tendsto (fun _ : ℕ => u x) atTop (𝓝 (u x)) := tendsto_const_nhds
    simpa only [one_smul, sub_self] using
      ((hχ1 x).smul hz).sub hz

theorem cutoff_memLp (χ : X3 → ℝ) (hχc : Continuous χ)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (u : Carrier muX) :
    MemLp (fun x => χ x • u x) (2 : ℝ≥0∞) muX := by
  apply (Lp.memLp u).of_le_mul
    (hχc.aestronglyMeasurable.smul (Lp.memLp u).1) (c := 1)
  filter_upwards with x
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 x).1]
  exact mul_le_mul_of_nonneg_right (hχ01 x).2 (norm_nonneg _)

end KWExh371

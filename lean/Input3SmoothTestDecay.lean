import Input3SmoothTestJets


set_option autoImplicit false
open MeasureTheory Set Input3PeriodicCubeFTC
open scoped ContDiff BigOperators
namespace Input3SmoothPeriodicTests

noncomputable def weight (n : Lattice) : ℝ := 1 + ∑ i, |(n i : ℝ)|

theorem weight_pos (n : Lattice) : 0 < weight n := by unfold weight; positivity

private theorem freq_lower (n : Lattice) (j : Fin 3) : |(n j : ℝ)| ≤ 2 * ‖frequency n j‖ := by
  simp only [frequency,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_mul,abs_of_nonneg Real.pi_pos.le,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  nlinarith [mul_nonneg (sub_nonneg.mpr Real.two_le_pi) (abs_nonneg (n j : ℝ)), abs_nonneg (n j : ℝ)]

/-- Uniform rapid decay of the true Fourier coefficients, for any prescribed
power on any compact height interval. -/
theorem uniform_weighted (F : Family) (hF : ContDiff ℝ ∞ F)
    (hP : ∀ y, Periodic (fun x => F (y,x))) (a b : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ Icc a b, ∀ n,
      (weight n)^N * ‖coefficient (fun x => F (y,x)) n‖ ≤ C := by
  choose C hC hdir using bound_direction F hF hP a b (N := N)
  obtain ⟨B,hB,hbase⟩ := bounded_coeff F hF.continuous a b
  let M := 1 + B + ∑ i, C i
  have hS : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => hC i)
  have hM : 0 < M := by dsimp [M]; linarith
  refine ⟨8^N * M, by positivity, ?_⟩
  intro y hy n
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 3 => |(n i : ℝ)|)
    Finset.univ_nonempty
  have hsum : (∑ i, |(n i : ℝ)|) ≤ 3 * |(n j : ℝ)| := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => |(n j : ℝ)|)
      (fun i hi => hj i hi)
  by_cases h1 : |(n j : ℝ)| ≤ 1
  · have hw : weight n ≤ 8 := by unfold weight; linarith
    have hb : ‖coefficient (fun x => F (y,x)) n‖ ≤ M := by
      apply (hbase y hy n).trans; dsimp [M]; linarith
    exact mul_le_mul (pow_le_pow_left₀ (weight_pos n).le hw N) hb (norm_nonneg _) (by positivity)
  · have hw : weight n ≤ 8 * ‖frequency n j‖ := by
      unfold weight; linarith [freq_lower n j]
    have hcj : C j ≤ M := by
      have := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ j)
      dsimp [M]; linarith
    calc
      _ ≤ (8 * ‖frequency n j‖)^N * ‖coefficient (fun x => F (y,x)) n‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_pos n).le hw N) (norm_nonneg _)
      _ = 8^N * (‖frequency n j‖^N * ‖coefficient (fun x => F (y,x)) n‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hdir j y hy n).trans hcj) (by positivity)

end Input3SmoothPeriodicTests

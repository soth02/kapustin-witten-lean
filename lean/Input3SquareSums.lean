import Input3SecondDifference
import Input3ShellMoment
open scoped BigOperators
open Input3SeparatedKernel Input3UniformModes Input3LatticeShells GmOffDiagSym159 GmOffDiagOverlap159 GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section
namespace Input3SquareSums

private theorem exp_sq (d r : ℝ) : (Real.exp (-(Real.pi/48)*d*r))^2 =
    Real.exp (-2*(Real.pi/48*d)*r) := by
  rw [←Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- A single band constant covers the full matrix entry-sum norm and every matrix entry. -/
theorem raw_norm (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : Fin 5) (y s : ℝ), c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c → y ≠ s →
      ∀ g : Lattice → ℝ, (∀ n, 0 ≤ g n ∧ g n ≤ N (coeff i y s n)) →
      Summable (fun n => (g n)^2) ∧ (∑' n, (g n)^2) ≤ B*((|y-s|)⁻¹)^5 := by
  obtain ⟨C,hC,H⟩ := Input3UniformModes.matrix_envelope c hc hc2
  refine ⟨Input3ShellMoment.K C 4,Input3ShellMoment.K_pos C 4 hC,?_⟩
  intro i y s hy hy' hs hs' hne g hg
  apply Input3ShellMoment.estimate (fun n => (g n)^2) (fun n => sq_nonneg _) C |y-s| 4
    (abs_pos.mpr (sub_ne_zero.mpr hne)) (abs_le.mpr ⟨by linarith,by linarith⟩)
  intro n
  have E : Real.exp (-(|y-s| * lam n)/2) ≤ Real.exp (-(Real.pi/48)* |y-s| *(shell n:ℝ)) := by
    rw [shell_real]
    apply Real.exp_le_exp.2
    nlinarith only [mul_le_mul_of_nonneg_left (Input3SecondDifference.radius_lower n) (abs_nonneg (y-s)),
      mul_nonneg (abs_nonneg (y-s)) (show 0 ≤ lam n from Real.sqrt_nonneg _)]
  have b : g n ≤ C*(1+(shell n:ℝ))*Real.exp (-(Real.pi/48)* |y-s| *(shell n:ℝ)) := by
    rw [shell_real]
    rw [shell_real] at E
    exact (hg n).2.trans ((H i y s hy hy' hs hs' n).trans (mul_le_mul_of_nonneg_left E (by positivity)))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg n).1 b 2)
    (sq_nonneg (1 + (shell n:ℝ)))).trans_eq ?_
  rw [mul_pow,mul_pow,exp_sq]
  ring

theorem second_norm (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ), c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c → y ≠ s →
      ∀ g : Lattice → ℝ, (∀ n, 0 ≤ g n ∧ g n ≤ N ((diff j)^[2] (coeff i y s) n)) →
      Summable (fun n => (g n)^2) ∧ (∑' n, (g n)^2) ≤ B*(|y-s|)⁻¹ := by
  obtain ⟨C,hC,H⟩ := Input3SecondDifference.l1_envelope c hc hc2
  refine ⟨Input3ShellMoment.K C 0,Input3ShellMoment.K_pos C 0 hC,?_⟩
  intro i j y s hy hy' hs hs' hne g hg
  rw [←pow_one ((|y-s|)⁻¹)]
  apply Input3ShellMoment.estimate (fun n => (g n)^2) (fun n => sq_nonneg _) C |y-s| 0
    (abs_pos.mpr (sub_ne_zero.mpr hne)) (abs_le.mpr ⟨by linarith,by linarith⟩)
  intro n
  have b := (hg n).2.trans (H i j y s hy hy' hs hs' n)
  rw [weight_eq,←shell_real] at b
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg n).1 b 2)
    (sq_nonneg (1 + (shell n:ℝ)))).trans_eq ?_
  rw [mul_pow,mul_pow,exp_sq,pow_zero,mul_one]
  field_simp

theorem raw (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : Fin 5) (y s : ℝ), c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c → y ≠ s →
      ∀ (k l : Fin 24), Summable (fun n => ‖coeff i y s n k l‖^2) ∧
        (∑' n, ‖coeff i y s n k l‖^2) ≤ B*((|y-s|)⁻¹)^5 := by
  obtain ⟨B,hB,H⟩ := raw_norm c hc hc2
  exact ⟨B,hB,fun i y s hy hy' hs hs' hn k l => H i y s hy hy' hs hs' hn _
    (fun n => ⟨norm_nonneg _,Input3UniformModes.entry_le _ k l⟩)⟩

theorem second (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ), c ≤ y → y ≤ 4-c → c ≤ s → s ≤ 4-c → y ≠ s →
      ∀ (k l : Fin 24), Summable (fun n => ‖((diff j)^[2] (coeff i y s) n) k l‖^2) ∧
        (∑' n, ‖((diff j)^[2] (coeff i y s) n) k l‖^2) ≤ B*(|y-s|)⁻¹ := by
  obtain ⟨B,hB,H⟩ := second_norm c hc hc2
  exact ⟨B,hB,fun i j y s hy hy' hs hs' hn k l => H i j y s hy hy' hs hs' hn _
    (fun n => ⟨norm_nonneg _,Input3UniformModes.entry_le _ k l⟩)⟩

end Input3SquareSums

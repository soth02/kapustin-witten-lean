import Input3SecondDifference
open scoped BigOperators
open GmOffDiagSym159 Input3SeparatedKernel
set_option autoImplicit false
noncomputable section
namespace Input3CollarSummable

theorem polynomial (d : ℝ) (hd : 0<d) :
    Summable (fun n : Lattice => (1+lam n)^2*Real.exp (-d*lam n)) := by
  let a := d/2
  let C := 2/a^2*Real.exp a
  have ha : 0<a := by dsimp [a]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsum := (GmVertical252.exp_weight_summable252 (a*(Real.pi/12)) (by positivity)).mul_left C
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (fun n => ?_) hsum
  have hL : 0 ≤ lam n := Real.sqrt_nonneg _
  have hh := Real.pow_div_factorial_le_exp (a*(1+lam n)) (by positivity) 2
  norm_num [Nat.factorial] at hh
  have h : (1+lam n)^2 ≤ (2/a^2)*Real.exp (a*(1+lam n)) := by
    apply (mul_le_mul_left (sq_pos_of_pos ha)).mp
    calc
      a^2*(1+lam n)^2 ≤ 2*Real.exp (a*(1+lam n)) := by nlinarith only [hh]
      _ = _ := by field_simp
  calc
    _ ≤ ((2/a^2)*Real.exp (a*(1+lam n)))*Real.exp (-d*lam n) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = C*Real.exp (-a*lam n) := by
      dsimp [C]
      simp only [mul_assoc,←Real.exp_add]
      congr 2
      dsimp [a]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      nlinarith only [mul_le_mul_of_nonneg_left (Input3SecondDifference.radius_lower n) ha.le]

end Input3CollarSummable

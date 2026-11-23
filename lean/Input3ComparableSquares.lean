import Input3ComparableStencil
import Input3SquareSums
open scoped BigOperators
open Input3SeparatedKernel Input3UniformModes Input3LatticeShells GmOffDiagSym159 GmOffDiagOverlap159 GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section
namespace Input3ComparableSquares

theorem second :
    ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
      0<y → y≤4 → 0<s → s≤4 → (max y s≤2*min y s) → y≠s → ∀ (k l : Fin 24),
      let f := fun n => ‖((diff j)^[2] (coeff i y s) n) k l‖^2
      Summable f ∧ (∑' n, f n) ≤ B*(max y s)^2*|y-s|⁻¹ := by
  obtain ⟨C,hC,H⟩ := Input3ComparableStencil.envelope
  refine ⟨Input3ShellMoment.K C 0,Input3ShellMoment.K_pos C 0 hC,?_⟩
  intro i j y s hy hy4 hs hs4 hor hn k l f
  let M := max y s
  have hM : 0<M := hy.trans_le (le_max_left _ _)
  have hM4 : M≤4 := max_le hy4 hs4
  let d := |y-s|
  have hd : 0<d := abs_pos.2 (sub_ne_zero.2 hn)
  have hd4 : d≤4 := abs_le.mpr ⟨by linarith,by linarith⟩
  let A := C*M
  have hA : 0<A := by dsimp [A]; positivity
  have Hs := Input3ShellMoment.estimate f (fun n => sq_nonneg _) A d 0 hd hd4
  have hsum : Summable f ∧ (∑' n, f n)≤Input3ShellMoment.K A 0*(d⁻¹)^(0+1) := by
    apply Hs
    intro n
    let g := ‖((diff j)^[2] (coeff i y s) n) k l‖
    have h := (entry_le ((diff j)^[2] (coeff i y s) n) k l).trans (H i j y s hy hy4 hs hs4 hor n)
    change g≤A*(weight n)⁻¹*Real.exp (-(d*lam n)/4) at h
    have he : Real.exp (-(d*lam n)/4)≤Real.exp (-(Real.pi/48*d)*(shell n:ℝ)) := by
      apply Real.exp_le_exp.2; rw [shell_real]
      nlinarith only [mul_le_mul_of_nonneg_right (Input3SecondDifference.radius_lower n) hd.le, mul_nonneg (mul_nonneg Real.pi_pos.le hd.le) (Finset.sum_nonneg (s:=Finset.univ) (fun k _ => abs_nonneg (n k:ℝ)))]
    have h' := h.trans (mul_le_mul_of_nonneg_left he (by have := weight_pos n; positivity))
    rw [weight_eq] at h'
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h' 2) (sq_nonneg (1+(shell n:ℝ)))).trans_eq ?_
    rw [mul_pow,mul_pow,←Real.exp_nat_mul,pow_zero,mul_one]
    have hne : (1+(shell n:ℝ))≠0 := by positivity
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(-(Real.pi/48*d)*(shell n:ℝ)) = -2*(Real.pi/48*d)*(shell n:ℝ) by ring]
    field_simp
  refine ⟨hsum.1,hsum.2.trans_eq ?_⟩
  change Input3ShellMoment.K A 0*(d⁻¹)^(0+1)=Input3ShellMoment.K C 0*M^2*d⁻¹
  dsimp [Input3ShellMoment.K,A]
  ring

end Input3ComparableSquares


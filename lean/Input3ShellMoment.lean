import Input3LatticeShells
import Input3GeometricMoments
import Mathlib.Data.Real.Pi.Bounds
open Input3SeparatedKernel Input3LatticeShells
set_option autoImplicit false
noncomputable section
namespace Input3ShellMoment

noncomputable def K (C : ℝ) (m : ℕ) := 8*C^2*(m.factorial:ℝ)*(Real.exp 1)^2*((Real.pi/48)⁻¹)^(m+1)

theorem K_pos (C : ℝ) (m : ℕ) (hC : 0<C) : 0<K C m := by unfold K; positivity

theorem estimate (f : Lattice → ℝ) (hf : ∀ n, 0 ≤ f n) (C d : ℝ) (m : ℕ)
    (hd : 0 < d) (hd4 : d ≤ 4)
    (h : ∀ n, (1+(shell n : ℝ))^2*f n ≤ C^2*(1+(shell n : ℝ))^m*
      Real.exp (-2*(Real.pi/48*d)*(shell n : ℝ))) :
    Summable f ∧ ∑' n, f n ≤ K C m*(d⁻¹)^(m+1) := by
  let a := Real.pi/48*d
  let b := fun k : ℕ => (1+(k:ℝ))^m*Real.exp (-2*a*(k:ℝ))
  let g := fun k : ℕ => C^2*b k/(1+(k:ℝ))^2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    nlinarith [mul_le_mul hd4 Real.pi_lt_four.le Real.pi_pos.le (by norm_num : (0:ℝ) ≤ 4)]
  have hp := Input3GeometricMoments.profile m a ha ha1
  have hsb : Summable b := hp.1
  have eq (k : ℕ) : 8*(1+(k:ℝ))^2*g k = (8*C^2)*b k := by
    dsimp [g]
    field_simp
    ring
  have hs := shell_sum f g hf (fun k => by dsimp [g,b]; positivity)
    (fun n => (le_div_iff₀ (by positivity)).2 (by dsimp [b]; linarith only [h n]))
    ((hsb.mul_left (8*C^2)).congr (fun k => (eq k).symm))
  refine ⟨hs.1,hs.2.trans ?_⟩
  simp only [eq,tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hp.2 (by positivity : 0 ≤ 8*C^2)).trans_eq ?_
  dsimp [K,a]
  rw [mul_inv_rev,mul_pow]
  ring

end Input3ShellMoment

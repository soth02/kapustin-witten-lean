import GrowingTools172
import FirstDiscriminator172
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmOffDiagGrowingColumnSixJet172
open GmOffDiagDenominatorSixJet166

theorem envelope_inverse (c : ℝ) (hc : 0 < c) :
    Envelope c 0 (fun y x => (x*y)⁻¹) := by
  refine ⟨(4/c)*180+1, by positivity, ?_, ?_⟩
  · intro y hy hy' n x hx
    exact (contDiffAt_id.mul contDiffAt_const).inv (mul_ne_zero (ne_of_gt hx) (by linarith))
  · intro y hy hy' m hm x hx
    have hy0 : 0 < y := by linarith
    have he : (fun x : ℝ => (x*y)⁻¹) = (fun x => (4/y)*t x) := by
      funext x; exact inverse_scale y x (ne_of_gt hy0)
    change |iteratedDeriv m (fun x : ℝ => (x*y)⁻¹) x| ≤ _
    rw [he, iteratedDeriv_const_mul (t_smooth m x (by linarith)), abs_mul,
      abs_of_pos (div_pos (by norm_num) hy0)]
    have ht : |iteratedDeriv m t x| ≤ 180 := by
      apply (t_jet_bound m x hx).trans
      have hm' : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 := by omega
      rcases hm' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Nat.factorial]
    have hdiv : 4/y ≤ 4/c := div_le_div_of_nonneg_left (by norm_num) hc hy
    have hp := mul_le_mul hdiv ht (abs_nonneg _) (by positivity : (0:ℝ) ≤ 4/c)
    simp only [zero_mul, Real.exp_zero, mul_one]
    linarith

theorem envelope_sinh (c : ℝ) (hc : 0 < c) :
    Envelope c 1 (fun y x => Real.sinh (x*y)) := by
  have h := envelope_scale (envelope_add (envelope_exp c hc 1 (Or.inl rfl))
    (envelope_scale (envelope_exp c hc (-1) (Or.inr rfl)) (-1))) (1/2)
  convert h using 1
  funext y x
  rw [Real.sinh_eq]
  ring

theorem envelope_cosh (c : ℝ) (hc : 0 < c) :
    Envelope c 1 (fun y x => Real.cosh (x*y)) := by
  have h := envelope_scale (envelope_add (envelope_exp c hc 1 (Or.inl rfl))
    (envelope_exp c hc (-1) (Or.inr rfl))) (1/2)
  convert h using 1
  funext y x
  rw [Real.cosh_eq]
  ring

theorem envelope_middle (c : ℝ) (hc : 0 < c) :
    Envelope c 1 (fun y x => Real.cosh (x*y)-Real.sinh (x*y)/(x*y)) := by
  have hp := envelope_mul (envelope_sinh c hc) (envelope_inverse c hc)
  have hp' : Envelope c 1 (fun y x => Real.sinh (x*y)*(x*y)⁻¹) := by simpa using hp
  have h := envelope_add (envelope_cosh c hc) (envelope_scale hp' (-1))
  convert h using 1
  funext y x
  simp only [div_eq_mul_inv]; ring

theorem envelope_last (c : ℝ) (hc : 0 < c) :
    Envelope c 1 (fun y x => Real.sinh (x*y)-3*Real.cosh (x*y)/(x*y)+
      3*Real.sinh (x*y)/(x*y)^2) := by
  have hhi := envelope_mul (envelope_cosh c hc) (envelope_inverse c hc)
  have hhi' : Envelope c 1 (fun y x => Real.cosh (x*y)*(x*y)⁻¹) := by simpa using hhi
  have hii := envelope_mul (envelope_inverse c hc) (envelope_inverse c hc)
  have hii' : Envelope c 0 (fun y x => (x*y)⁻¹*(x*y)⁻¹) := by simpa using hii
  have hsii := envelope_mul (envelope_sinh c hc) hii'
  have hsii' : Envelope c 1 (fun y x => Real.sinh (x*y)*((x*y)⁻¹*(x*y)⁻¹)) := by simpa using hsii
  have h := envelope_add (envelope_add (envelope_sinh c hc) (envelope_scale hhi' (-3)))
    (envelope_scale hsii' 3)
  convert h using 1
  funext y x
  simp only [div_eq_mul_inv, inv_pow]; ring

end GmOffDiagGrowingColumnSixJet172

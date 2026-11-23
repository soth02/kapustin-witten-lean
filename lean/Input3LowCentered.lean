import Input3LowScaled
open Input3EulerColumns Input3RadialCenter
set_option autoImplicit false
noncomputable section
namespace Input3LowCentered

theorem jets : ∃ C : ℝ, 0<C ∧ ∀ (p q : Bool) (a : ℕ), (a=1 ∨ a=2) → ∀ x z r : ℝ,
    0<z → z≤x → x≤4 → 1<r → r*x≤1 → ∀ k : ℕ, k≤2 →
    |iteratedDeriv k (fun t => F p q a x z t-center p q a x z r) r| ≤ C*(r*x)*(r⁻¹)^k := by
  obtain ⟨A,hA,H⟩ := Input3LowScaled.scaled
  refine ⟨Input3LowOuter.C+6*A,by have := Input3LowOuter.Cpos; positivity,?_⟩
  intro p q a ha x z r hz hzx hx4 hr hU k hk
  have hx := hz.trans_le hzx
  have hr0 : 0<r := by linarith
  have hux := mul_pos hr0 hx
  have hC := Input3LowOuter.Cpos
  obtain ⟨h1,h2⟩ := H p q a ha x z r hz hzx hx4 hr.le hU
  have h1' : |F1 p q a x z r|≤2*A*(r*x) := by linarith only [h1]
  have h2' : |F2 p q a x z r|≤4*A*(r*x) := by
    nlinarith only [h2,mul_le_mul_of_nonneg_left hU (mul_nonneg hA.le hux.le)]
  let B := Input3LowOuter.C+6*A
  change _ ≤ B*(r*x)*(r⁻¹)^k
  rcases Nat.eq_zero_or_pos k with rfl|hk'
  · simp only [iteratedDeriv_zero,pow_zero,mul_one,center,if_pos hU]
    have h := Input3LowOuter.residual p q a ha x z r hz hzx hU hr.le
    apply h.trans
    dsimp only [B]
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_one hx).2 hzx) (mul_nonneg hC.le hux.le),mul_nonneg hA.le hux.le]
  · have hf : iteratedDeriv k (fun t => F p q a x z t-center p q a x z r) r=iteratedDeriv k (F p q a x z) r := by
      rw [show (fun t => F p q a x z t-center p q a x z r)=(fun t => -center p q a x z r+F p q a x z t) by funext t; ring]
      exact iteratedDeriv_const_add hk' _
    rw [hf]
    interval_cases k
    · rw [iteratedDeriv_one,(fder p q a ha hx hz hr.le).deriv,abs_div,abs_of_pos hr0,pow_one,←div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ hr0.le
      dsimp only [B]; nlinarith only [h1',mul_nonneg hC.le hux.le,mul_nonneg hA.le hux.le]
    · rw [Input3EulerDerivatives.second p q a ha hx hz hr,abs_div,abs_of_nonneg (sq_nonneg r),inv_pow,←div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ (sq_nonneg r)
      apply (abs_sub _ _).trans
      dsimp [B]; nlinarith only [h1',h2',mul_nonneg hC.le hux.le]

end Input3LowCentered

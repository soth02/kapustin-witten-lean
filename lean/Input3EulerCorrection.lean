import Input3EulerColumns
import Input3UniformCollarBlocks
open GmOffDiagSym159 Input3CollarBlocks Input3EulerColumns
set_option autoImplicit false
noncomputable section
namespace Input3EulerCorrection

theorem q_bounds :
    ∃ A : ℝ, 0<A ∧ ∀ a : ℕ, (a=1 ∨ a=2) → ∀ L : ℝ, 1≤L →
      |q1 a L|≤A*Real.exp (-7*L) ∧ |q2 a L|≤A*Real.exp (-7*L) := by
  obtain ⟨C,hC,H⟩ := GmOffDiagUpperCoefficientSixJet169.upper_coefficient_sixjet169
  refine ⟨3*C,by positivity,?_⟩
  intro a ha L hl
  have hL : 0≤L := by linarith
  have h1 : |deriv (qa a) L| ≤ C*Real.exp (-8*L) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (H a ha).2 1 (by decide) L hl
  have h2 : |iteratedDeriv 2 (qa a) L| ≤ C*Real.exp (-8*L) := (H a ha).2 2 (by decide) L hl
  have he1 : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have he2 : L^2≤2*Real.exp L := by
    have h := Real.pow_div_factorial_le_exp L hL 2
    norm_num [Nat.factorial] at h
    linarith
  have he : Real.exp L*Real.exp (-8*L)=Real.exp (-7*L) := by rw [←Real.exp_add]; congr 1; ring
  have hb1 : |q1 a L|≤C*Real.exp (-7*L) := by
    rw [q1,abs_mul,abs_of_nonneg hL]
    have h := mul_le_mul he1 h1 (abs_nonneg _) (Real.exp_pos L).le
    nlinarith only [h,congrArg (fun t : ℝ => C*t) he]
  have hb2 : |L^2*iteratedDeriv 2 (qa a) L|≤2*C*Real.exp (-7*L) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg L)]
    have h := mul_le_mul he2 h2 (abs_nonneg _) (by positivity)
    nlinarith only [h,congrArg (fun t : ℝ => C*t) he]
  have hpos := mul_pos hC (Real.exp_pos (-7*L))
  exact ⟨by linarith,(abs_add_le _ _).trans (by linarith)⟩

noncomputable def P (x z L : ℝ) := (z/x)*(1+L*x)^2*Real.exp (-(L*x)/4)

theorem correction (A x z L : ℝ) (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2)
    (hz : 0<z) (hzx : 2*z≤x) (hx4 : x≤4) (hl : 1≤L) {Q : ℝ}
    (hQ : |Q|≤A*Real.exp (-7*L)) (hA : 0≤A) :
    |Q*B p q a x z L| ≤ A*(L*x)*P x z L := by
  let U := L*x
  let t := z/x
  have hx : 0<x := by linarith
  have hL : 0<L := by linarith
  have hU : 0<U := mul_pos hL hx
  have ht : 0≤t := (div_pos hz hx).le
  have ht' : t≤1 := (div_le_one hx).2 (by linarith)
  have hR : |R p a U|≤Real.exp U := by
    cases p
    · exact (Input3CollarColumns.regular a U hU).2.1
    · exact (Input3CollarColumns.regular a U hU).1.1
  have hr := Input3UniformCollarColumns.regular_order q a ha (L*z) (mul_pos hL hz)
  have htU : L*z=t*U := by dsimp [t,U]; field_simp; ring
  have hp : (L*z)^a ≤ t*U*(1+U)^2 := by
    rw [htU]
    rcases ha with rfl|rfl
    · simp only [pow_one]; nlinarith only [mul_nonneg ht (sq_nonneg U),mul_nonneg ht (pow_nonneg hU.le 3)]
    · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' ht) (sq_nonneg U)
      nlinarith only [hh,mul_nonneg ht hU.le,mul_nonneg ht (sq_nonneg U),mul_nonneg ht (pow_nonneg hU.le 3)]
  have he : Real.exp (-7*L)*Real.exp U*Real.exp (L*z) ≤ Real.exp (-U/4) := by
    rw [←Real.exp_add,←Real.exp_add]; apply Real.exp_le_exp.2
    dsimp only [U]
    nlinarith only [mul_le_mul_of_nonneg_left hzx hL.le,mul_le_mul_of_nonneg_left hx4 hL.le]
  dsimp only [B]
  simp only [abs_mul]
  refine (mul_le_mul hQ (mul_le_mul hR hr (abs_nonneg _) (Real.exp_pos _).le)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hA (Real.exp_pos _).le)).trans ?_
  change A*Real.exp (-7*L)*(Real.exp U*((L*z)^a*Real.exp (L*z))) ≤ A*U*(t*(1+U)^2*Real.exp (-U/4))
  calc
    _ = A*((L*z)^a*(Real.exp (-7*L)*Real.exp U*Real.exp (L*z))) := by ring
    _ ≤ A*((t*U*(1+U)^2)*Real.exp (-U/4)) := by gcongr
    _ = _ := by ring

end Input3EulerCorrection

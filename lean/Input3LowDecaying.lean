import Input3LowTaylor
open GmOffDiagSym159 Input3LowTaylor Input3CollarColumns
set_option autoImplicit false
noncomputable section
namespace Input3LowDecaying

theorem scaled (a : ℕ) (ha : a=1 ∨ a=2) (u : ℝ) (hu : 0<u) (hu1 : u≤1) :
    |Vp a u*u^a| ≤ 2*u ∧ |Vm a u*u^a + m a| ≤ 7*u := by
  let e := Real.exp (-u)
  have he : 0≤e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr hu.le)
  have herror : 1-e ≤ u := by have := Real.add_one_le_exp (-u); dsimp [e]; linarith
  have hu2 : u^2≤u := by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hu1)]
  have he2 := mul_le_mul_of_nonneg_left he1 hu.le
  have he3 := mul_le_mul_of_nonneg_left he1 (sq_nonneg u)
  rcases ha with rfl|rfl
  · simp only [Vp,Vm,if_true,pow_one,m]
    change |e*u|≤2*u ∧ |-(1+1/u)*e*u+1|≤7*u
    rw [abs_of_nonneg (mul_nonneg he hu.le),show -(1+1/u)*e*u+1=1-e-u*e by field_simp; ring]
    exact ⟨by nlinarith,abs_le.2 ⟨by nlinarith,by nlinarith [mul_nonneg hu.le he]⟩⟩
  · simp only [Vp,Vm,if_neg (by decide : ¬(2:ℕ)=1),m]
    change |(1+1/u)*e*u^2|≤2*u ∧ |-(1+3/u+3/u^2)*e*u^2+3|≤7*u
    rw [show (1+1/u)*e*u^2=(u^2+u)*e by field_simp; ring,
      show -(1+3/u+3/u^2)*e*u^2+3=3*(1-e)-3*u*e-u^2*e by field_simp; ring,
      abs_of_nonneg (mul_nonneg (by positivity) he)]
    exact ⟨by nlinarith,abs_le.2 ⟨by nlinarith,by nlinarith [mul_nonneg hu.le he,mul_nonneg (sq_nonneg u) he]⟩⟩

noncomputable def K : ℝ := 10+4*Real.exp 1

theorem Kpos : 0<K := by dsimp [K]; positivity

theorem corrected (a : ℕ) (ha : a=1 ∨ a=2) (u L : ℝ) (hu : 0<u) (hu1 : u≤1) (hL : 1≤L) :
    |(Vp a u - Rp a u*qa a L)*u^a| ≤ K*u ∧
    |(Vm a u - Rm a u*qa a L)*u^a + m a| ≤ K*u := by
  have hpow : u^a≤u := by rcases ha with rfl|rfl; simp; nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hu1)]
  have hq : |qa a L| ≤ 4 := by
    refine (correction a ha L hL).trans ?_
    have h : Real.exp (-8*L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have ha' := regular a u hu
  have b (r : ℝ) (hr : |r|≤Real.exp u) : |r*qa a L*u^a| ≤ (4*Real.exp 1)*u := by
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hu.le _)]
    have h := mul_le_mul (hr.trans (Real.exp_le_exp.2 hu1)) hq (abs_nonneg _) (Real.exp_pos _).le
    nlinarith only [mul_le_mul h hpow (pow_nonneg hu.le _) (by positivity)]
  obtain ⟨h1,h2⟩ := scaled a ha u hu hu1
  dsimp only [K]
  constructor
  · rw [sub_mul]
    refine (abs_sub _ _).trans ?_; nlinarith only [h1,b _ ha'.1.1,hu]
  · rw [show (Vm a u-Rm a u*qa a L)*u^a + m a = (Vm a u*u^a+m a)-Rm a u*qa a L*u^a by ring]
    refine (abs_sub _ _).trans ?_; nlinarith only [h2,b _ ha'.2.1,hu]

end Input3LowDecaying

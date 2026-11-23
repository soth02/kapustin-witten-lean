import Input3LowDecaying
open GmOffDiagSym159 Input3LowTaylor Input3CollarBlocks
set_option autoImplicit false
noncomputable section
namespace Input3LowOuter

noncomputable def C := (Input3LowDecaying.K+3)*Real.exp 1

theorem Cpos : 0<C := by dsimp [C]; have := Input3LowDecaying.Kpos; positivity

theorem normalized (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) (u v L : ℝ)
    (hv : 0<v) (hvu : v≤u) (hu1 : u≤1) (hL : 1≤L) :
    let A := (V p a u-R p a u*qa a L)*u^a
    let B := R q a v/v^a
    |A*B-(if p=false ∧ q=true then -1 else 0)| ≤ C*u := by
  intro A B
  have hu := hv.trans_le hvu
  have hv1 := hvu.trans hu1
  have hm : 0<m a ∧ m a≤3 := by rcases ha with rfl|rfl <;> norm_num [m]
  have hReg := Input3LowTaylor.regular_normalized a ha v hv hv1
  have hCor := Input3LowDecaying.corrected a ha u L hu hu1 hL
  have hEn : 0<Real.exp 1 := Real.exp_pos _
  have hK := Input3LowDecaying.Kpos
  have hAbs : |B|≤Real.exp 1 := by
    dsimp only [B]; rw [abs_div,abs_of_pos (pow_pos hv a),div_le_iff₀ (pow_pos hv a)]
    have h := Input3UniformCollarColumns.regular_order q a ha v hv
    exact h.trans (by rw [mul_comm]; gcongr)
  have hSmall {q : Bool} (hq : q=false) : |R q a v/v^a| ≤ Real.exp 1*u := by
    subst q
    rw [abs_div,abs_of_pos (pow_pos hv a),div_le_iff₀ (pow_pos hv a)]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvu hEn.le) (pow_pos hv a).le
    change |Rm a v| ≤ _
    exact hReg.2.trans (by rw [pow_succ]; nlinarith only [hh])
  cases p
  · have hA : |A + m a| ≤ Input3LowDecaying.K*u := hCor.2
    cases q
    · have badj : |A| ≤ Input3LowDecaying.K+3 := by
        have h := abs_sub (A + m a) (m a)
        rw [add_sub_cancel_right,abs_of_pos hm.1] at h
        nlinarith only [h,hA,hm.2,mul_le_mul_of_nonneg_left hu1 hK.le]
      simp only [Bool.false_eq_true,not_false_eq_true,and_false,if_false,sub_zero,abs_mul]
      have h := mul_le_mul badj (hSmall (q:=false) rfl) (abs_nonneg B) (by linarith)
      simpa only [C,mul_assoc] using h
    · change |A*B-(-1)| ≤ _
      have heq : A*B-(-1) = (A+m a)*B - m a*(B-(m a)⁻¹) := by field_simp [hm.1.ne']; ring
      rw [heq]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos hm.1]
      have h1 := mul_le_mul hA hAbs (abs_nonneg B) (by positivity)
      have h2 := mul_le_mul hm.2 hReg.1 (abs_nonneg _) (by norm_num : (0:ℝ)≤3)
      change _ + m a * |Rp a v/v^a-(m a)⁻¹| ≤ _
      dsimp only [C]
      nlinarith only [h1,h2,mul_le_mul_of_nonneg_left hvu hEn.le]
  · have hA : |A| ≤ Input3LowDecaying.K*u := hCor.1
    simp only [Bool.true_eq_false,false_and,if_false,sub_zero,abs_mul]
    have h := mul_le_mul hA hAbs (abs_nonneg B) (by positivity)
    dsimp only [C]
    nlinarith only [h,mul_pos hu hEn]

theorem residual (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) (x z L : ℝ)
    (hz : 0<z) (hzx : z≤x) (hu1 : L*x≤1) (hL : 1≤L) :
    |(V p a (L*x)-R p a (L*x)*qa a L)*R q a (L*z)-
      (z/x)^a*(if p=false ∧ q=true then -1 else 0)| ≤ C*(z/x)*(L*x) := by
  have hx := hz.trans_le hzx
  have hLp : 0<L := by linarith
  let u := L*x
  let v := L*z
  let t := z/x
  let b : ℝ := if p=false ∧ q=true then -1 else 0
  have hu : 0<u := mul_pos hLp hx
  have hv : 0<v := mul_pos hLp hz
  have ht : 0≤t := (div_pos hz hx).le
  have ht1 : t≤1 := (div_le_one hx).2 hzx
  have hpow : t^a≤t := by rcases ha with rfl|rfl; simp; nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have h := normalized p q a ha u v L hv (mul_le_mul_of_nonneg_left hzx hLp.le) hu1 hL
  change |(V p a u-R p a u*qa a L)*u^a*(R q a v/v^a)-b| ≤ C*u at h
  change |(V p a u-R p a u*qa a L)*R q a v-t^a*b| ≤ _
  have heq : t^a*((V p a u-R p a u*qa a L)*u^a*(R q a v/v^a)-b) =
      (V p a u-R p a u*qa a L)*R q a v-t^a*b := by
    rw [show t=v/u by dsimp [t,u,v]; field_simp; ring,div_pow]
    field_simp [hu.ne',hv.ne']; ring
  rw [←heq,abs_mul,abs_of_nonneg (pow_nonneg ht _)]
  have h' := mul_le_mul hpow h (abs_nonneg _) ht
  change _ ≤ C*t*u
  convert h' using 1
  ring

end Input3LowOuter

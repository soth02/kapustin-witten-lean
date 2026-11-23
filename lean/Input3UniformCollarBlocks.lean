import Input3UniformCollarColumns
open GmOffDiagSym159 Input3CollarBlocks Input3CollarColumns Input3UniformCollarColumns
open GmAffineEntrySumNorm1301 Input3CollarMatrix
set_option autoImplicit false
noncomputable section
namespace Input3UniformCollarBlocks

theorem scalar (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) (x z L : ℝ)
    (hz : 0 < z) (hzx : 2*z≤x) (hx4 : x≤4) (hL : 1 ≤ L) :
    |(V p a (L*x)-R p a (L*x)*qa a L)*R q a (L*z)| ≤
      11*(z/x)*(1+L*x)^2*Real.exp (-(L*x)/2) := by
  let U := L*x
  let t := z/x
  have hx : 0<x := by linarith
  have hLp : 0<L := by linarith
  have hU : 0<U := mul_pos hLp hx
  have ht0 : 0≤t := (div_pos hz hx).le
  have ht1 : t≤1 := (div_le_one hx).2 (by linarith)
  have hV := decaying_order p a ha U hU
  have hR : |R p a U| ≤ Real.exp U := by
    cases p
    · exact (regular a U hU).2.1
    · exact (regular a U hU).1.1
  have hq := mul_le_mul hR (correction a ha L hL) (abs_nonneg _) (Real.exp_pos _).le
  have he : Real.exp U*Real.exp (-8*L) ≤ Real.exp (-U) := by
    rw [←Real.exp_add]; apply Real.exp_le_exp.2
    dsimp [U]; nlinarith [mul_le_mul_of_nonneg_left hx4 hLp.le]
  have hc : |V p a U-R p a U*qa a L| ≤ 11*(1+(U⁻¹)^a)*Real.exp (-U) := by
    have h := abs_sub (V p a U) (R p a U*qa a L)
    rw [abs_mul] at h
    nlinarith only [h,hV,hq,he,mul_nonneg (pow_nonneg (inv_nonneg.mpr hU.le) a) (Real.exp_pos (-U)).le]
  have hs := regular_order q a ha (L*z) (mul_pos hLp hz)
  have he2 : Real.exp (-U)*Real.exp (L*z) ≤ Real.exp (-U/2) := by
    rw [←Real.exp_add]; apply Real.exp_le_exp.2
    dsimp [U]; nlinarith [mul_le_mul_of_nonneg_left hzx hLp.le]
  have htheta : t^a ≤ t := by
    rcases ha with rfl|rfl
    · simp
    · nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hp : 1+U^a ≤ (1+U)^2 := by rcases ha with rfl|rfl <;> nlinarith [sq_nonneg U]
  have hra : (1+(U⁻¹)^a)*(L*z)^a = (1+U^a)*t^a := by
    rw [show L*z=U*t by dsimp [U,t]; field_simp; ring,mul_pow,inv_pow]
    field_simp [hU.ne']
    ring
  rw [abs_mul]
  refine (mul_le_mul hc hs (abs_nonneg _) (by positivity)).trans ?_
  change _ ≤ 11*t*(1+U)^2*Real.exp (-U/2)
  calc
    11*(1+(U⁻¹)^a)*Real.exp (-U)*((L*z)^a*Real.exp (L*z)) =
        11*((1+(U⁻¹)^a)*(L*z)^a)*(Real.exp (-U)*Real.exp (L*z)) := by ring
    _ = 11*((1+U^a)*t^a)*(Real.exp (-U)*Real.exp (L*z)) := by rw [hra]
    _ ≤ 11*((1+U)^2*t)*Real.exp (-U/2) := by gcongr
    _ = _ := by ring

private theorem negative {x M : ℝ} (h : |x| ≤ M) : abs (-x) ≤ M := by simpa only [abs_neg] using h

theorem lower (n : Fin 3 → ℤ) (hn : n≠0) (a : ℕ) (ha : a=1 ∨ a=2) (y s : ℝ)
    (hs : 0<s) (hsy : 2*s≤y) (hy : y≤4) :
    N (kPlusBlk n a y s) ≤ 11*(s/y)*(1+lam n*y)^2*Real.exp (-(lam n*y)/2)*Psize a := by
  have H (p q) := scalar p q a ha y s (lam n) hs hsy hy (GmLatticeValues213.lattice_radius n hn)
  apply b_bound _ hn
  · convert H true false using 2
    dsimp [R,V]; ring
  · convert negative (H true true) using 2
    dsimp [R,V]; ring
  · convert H false false using 2
    dsimp [R,V]; ring
  · convert negative (H false true) using 2
    dsimp [R,V]; ring

theorem upper (n : Fin 3 → ℤ) (hn : n≠0) (a : ℕ) (ha : a=1 ∨ a=2) (y s : ℝ)
    (hy : 0<y) (hys : 2*y≤s) (hs : s≤4) :
    N (kMinusBlk n a y s) ≤ 11*(y/s)*(1+lam n*s)^2*Real.exp (-(lam n*s)/2)*Psize a := by
  have H (p q) := scalar p q a ha s y (lam n) hy hys hs (GmLatticeValues213.lattice_radius n hn)
  apply b_bound _ hn
  · convert H false true using 2
    dsimp [R,V]; ring
  · convert negative (H true true) using 2
    dsimp [R,V]; ring
  · convert H false false using 2
    dsimp [R,V]; ring
  · convert negative (H true false) using 2
    dsimp [R,V]; ring

end Input3UniformCollarBlocks

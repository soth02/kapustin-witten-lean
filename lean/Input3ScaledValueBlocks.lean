import Input3UniformCollarModes
import Input3LowRows

open GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3SeparatedKernel Input3CollarMatrix
open Input3CollarBlocks Input3CollarColumns Input3UniformCollarColumns
set_option autoImplicit false
noncomputable section
namespace Input3UniformNearSymbol

theorem reg (p : Bool) (a : ℕ) {t : ℝ} (ht : 0<t) : |R p a t| ≤ Real.exp t := by
  cases p
  · exact (regular a t ht).2.1
  · exact (regular a t ht).1.1

/-- The full corrected ordered product on all height pairs, including either face
limit and coincident interior heights. The constant is independent of the heights. -/
theorem scalar (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) {z x L : ℝ}
    (hz : 0<z) (hzx : z≤x) (hx : x≤4) (hL : 1≤L) :
    |(V p a (L*x)-R p a (L*x)*qa a L)*R q a (L*z)| ≤ 22*Real.exp (-(x-z)*L) := by
  let U := L*x
  let Z := L*z
  have hLp : 0<L := by linarith
  have hU : 0<U := mul_pos hLp (hz.trans_le hzx)
  have hZ : 0<Z := mul_pos hLp hz
  have hzu : Z≤U := mul_le_mul_of_nonneg_left hzx hLp.le
  have hq := mul_le_mul (reg p a hU) (correction a ha L hL) (abs_nonneg _) (Real.exp_pos _).le
  have he : Real.exp U*Real.exp (-8*L) ≤ Real.exp (-U) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    dsimp [U]; nlinarith [mul_le_mul_of_nonneg_left hx hLp.le]
  have hV := decaying_order p a ha U hU
  have hC : |V p a U-R p a U*qa a L| ≤ 11*(1+(U⁻¹)^a)*Real.exp (-U) := by
    have e := abs_sub (V p a U) (R p a U*qa a L)
    rw [abs_mul] at e
    nlinarith only [e,hV,hq,he,mul_nonneg (pow_nonneg (inv_nonneg.mpr hU.le) a) (Real.exp_pos (-U)).le]
  let m := min (Z^a) 1
  have hm : 0 ≤ m := le_min (pow_nonneg hZ.le _) zero_le_one
  have hR : |R q a Z| ≤ m*Real.exp Z := by
    dsimp [m]
    rcases le_total (Z^a) 1 with h|h
    · rw [min_eq_left h]; exact regular_order q a ha Z hZ
    · rw [min_eq_right h,one_mul]; exact reg q a hZ
  have hp : (U⁻¹)^a * m ≤ 1 := by
    rw [inv_pow]
    have h : m ≤ U^a := (min_le_left ..).trans (pow_le_pow_left₀ hZ.le hzu _)
    exact (inv_mul_le_iff₀ (pow_pos hU a)).mpr (by simpa using h)
  have hprod : (1+(U⁻¹)^a)*m ≤ 2 := by
    nlinarith only [min_le_right (Z^a) (1:ℝ),hp,show m = min (Z^a) 1 from rfl]
  have e := mul_le_mul hC hR (abs_nonneg _) (by positivity)
  rw [abs_mul]
  calc
    _ ≤ 11*(1+(U⁻¹)^a)*Real.exp (-U)*(m*Real.exp Z) := e
    _ = 11*((1+(U⁻¹)^a)*m)*Real.exp (-U+Z) := by rw [Real.exp_add]; ring
    _ ≤ 22*Real.exp (-U+Z) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = _ := by congr 2; dsimp [U,Z]; ring

private theorem negative {x M : ℝ} (h : |x| ≤ M) : abs (-x) ≤ M := by simpa only [abs_neg] using h

theorem lower (n : Fin 3 → ℤ) (hn : n≠0) (a : ℕ) (ha : a=1 ∨ a=2) (y s : ℝ)
    (hs : 0<s) (hsy : s≤y) (hy : y≤4) :
    N (kPlusBlk n a y s) ≤ 22*Real.exp (-(y-s)*lam n)*Psize a := by
  have H (p q) := scalar p q a ha hs hsy hy (GmLatticeValues213.lattice_radius n hn)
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
    (hy : 0<y) (hys : y≤s) (hs : s≤4) :
    N (kMinusBlk n a y s) ≤ 22*Real.exp (-(s-y)*lam n)*Psize a := by
  have H (p q) := scalar p q a ha hy hys hs (GmLatticeValues213.lattice_radius n hn)
  apply b_bound _ hn
  · convert H false true using 2
    dsimp [R,V]; ring
  · convert negative (H true true) using 2
    dsimp [R,V]; ring
  · convert H false false using 2
    dsimp [R,V]; ring
  · convert negative (H true false) using 2
    dsimp [R,V]; ring

end Input3UniformNearSymbol

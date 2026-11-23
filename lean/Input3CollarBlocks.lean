import Input3CollarColumns
import Input3CollarMatrix
open GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3CollarColumns Input3CollarMatrix
set_option autoImplicit false
noncomputable section
namespace Input3CollarBlocks

noncomputable def R (p : Bool) := if p then Rp else Rm
noncomputable def V (p : Bool) := if p then Vp else Vm

theorem corrected (p : Bool) (a : ℕ) (ha : a=1 ∨ a=2) (y x L : ℝ)
    (hy : 0<y) (hyx : y≤x) (hx : x≤4) (hL : 1 ≤ L) :
    |V p a (L*x)-R p a (L*x)*qa a L| ≤ (D y+4)*Real.exp (-(L*x)) := by
  have hL0 : 0<L := by linarith
  have hx0 := hy.trans_le hyx
  have hxx : y ≤ L*x := by nlinarith [mul_le_mul_of_nonneg_right hL hx0.le]
  have hV : |V p a (L*x)| ≤ D y*Real.exp (-(L*x)) := by
    cases p
    · exact (decaying a y (L*x) hy hxx).2
    · exact (decaying a y (L*x) hy hxx).1
  have hR : |R p a (L*x)| ≤ Real.exp (L*x) := by
    cases p
    · exact (regular a (L*x) (mul_pos hL0 hx0)).2.1
    · exact (regular a (L*x) (mul_pos hL0 hx0)).1.1
  have hq := mul_le_mul hR (correction a ha L hL) (abs_nonneg _) (Real.exp_pos _).le
  have he : Real.exp (L*x)*Real.exp (-8*L) ≤ Real.exp (-(L*x)) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left hx hL0.le]
  have ht := abs_sub (V p a (L*x)) (R p a (L*x)*qa a L)
  rw [abs_mul] at ht
  nlinarith only [ht,hV,hq,he]

/-- The regular source factor may retain Lz on the lower collar, or use the bounded envelope. -/
theorem ordered (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) (y x z L t : ℝ)
    (hy : 0<y) (hyx : y≤x) (hx : x≤4) (hz : 0<z) (hL : 1 ≤ L)
    (ht : t=1 ∨ t=L*z) :
    |(V p a (L*x)-R p a (L*x)*qa a L)*R q a (L*z)| ≤
      (D y+4)*t*Real.exp (-(x-z)*L) := by
  have hz' : 0<L*z := mul_pos (by linarith) hz
  have hh (q : Bool) : |R q a (L*z)| ≤ t*Real.exp (L*z) := by
    rcases ht with rfl|rfl
    · cases q
      · simpa only [one_mul] using (regular a (L*z) hz').2.1
      · simpa only [one_mul] using (regular a (L*z) hz').1.1
    · cases q
      · exact (regular a (L*z) hz').2.2
      · exact (regular a (L*z) hz').1.2
  rw [abs_mul]
  have hD : 0 ≤ D y + 4 := by dsimp [D]; positivity
  apply (mul_le_mul (corrected p a ha y x L hy hyx hx hL) (hh q) (abs_nonneg _)
    (mul_nonneg hD (Real.exp_pos _).le)).trans_eq
  rw [show -(x-z)*L = -(L*x)+(L*z) by ring,Real.exp_add]
  ring

private theorem negative {x M : ℝ} (h : |x| ≤ M) : abs (-x) ≤ M := by simpa only [abs_neg] using h

theorem lower (n : Fin 3 → ℤ) (hn : n ≠ 0) (a : ℕ) (ha : a=1 ∨ a=2) (y s : ℝ)
    (hy : 0<y) (hy4 : y≤4) (hs : 0<s) :
    N (kPlusBlk n a y s) ≤ (D y+4)*(lam n*s)*Real.exp (-(y-s)*lam n)*Psize a := by
  have H := fun p q => ordered p q a ha y y s (lam n) (lam n*s) hy le_rfl hy4 hs
    (GmLatticeValues213.lattice_radius n hn) (Or.inr rfl)
  apply b_bound _ hn
  · convert H true false using 2
    dsimp [R,V]
    ring
  · convert negative (H true true) using 2
    dsimp [R,V]
    ring
  · convert H false false using 2
    dsimp [R,V]
    ring
  · convert negative (H false true) using 2
    dsimp [R,V]
    ring

theorem upper (n : Fin 3 → ℤ) (hn : n ≠ 0) (a : ℕ) (ha : a=1 ∨ a=2) (y s : ℝ)
    (hy : 0<y) (hys : y≤s) (hs4 : s≤4) :
    N (kMinusBlk n a y s) ≤ (D y+4)*Real.exp (-(s-y)*lam n)*Psize a := by
  have H (p q) := ordered p q a ha y s y (lam n) 1 hy hys hs4 hy
    (GmLatticeValues213.lattice_radius n hn) (Or.inl rfl)
  simp only [mul_one] at H
  apply b_bound _ hn
  · convert H false true using 2
    dsimp [R,V]
    ring
  · convert negative (H true true) using 2
    dsimp [R,V]
    ring
  · convert H false false using 2
    dsimp [R,V]
    ring
  · convert negative (H true false) using 2
    dsimp [R,V]
    ring

end Input3CollarBlocks

import Input2PolynomialIdentity
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
namespace Input2ExceptionalChart
open Input2IntervalPolynomial

noncomputable def power (f : Formula) : ℕ → Formula
  | 0 => .lit [1]
  | n+1 => .times (power f n) f

theorem power_real (f : Formula) (t : ℝ) (n : ℕ) : Formula.real t (power f n) = (Formula.real t f)^n := by
  induction n with
  | zero => simp [power,Formula.real,value]
  | succ n ih => simp [power,Formula.real,ih,pow_succ]

abbrev Term := ℤ × ℕ × ℕ

noncomputable def evalPair (b r : ℝ) : List Term → ℝ
  | [] => 0
  | w :: ws => (w.1 : ℝ)*b^w.2.1*r^w.2.2 + evalPair b r ws

/-- Clear the common stereographic denominator (1+t²)^L in a b,r polynomial. -/
noncomputable def liftPair (L : ℕ) : List Term → Formula
  | [] => .lit []
  | w :: ws => .plus
      (.times (.times (.times (.lit [w.1]) (power (.lit [0,2]) w.2.1))
        (power (.lit [1,0,-1]) w.2.2)) (power (.lit [1,0,1]) (L-(w.2.1+w.2.2))))
      (liftPair L ws)

private theorem monomial (b r t : ℝ) (hb : b*(1+t^2)=2*t) (hr : r*(1+t^2)=1-t^2)
    (i j L : ℕ) (hd : i+j≤L) :
    (2*t)^i*(1-t^2)^j*(1+t^2)^(L-(i+j)) = (1+t^2)^L*b^i*r^j := by
  rw [← hb, ← hr, mul_pow, mul_pow]
  have h : i+j+(L-(i+j))=L := by omega
  conv_rhs => rw [← h, pow_add, pow_add]
  ring

theorem lift_real (b r t : ℝ) (hb : b*(1+t^2)=2*t) (hr : r*(1+t^2)=1-t^2) (L : ℕ) (p : List Term)
    (hp : (p.all fun w => decide (w.2.1+w.2.2≤L))=true) :
    Formula.real t (liftPair L p) = (1+t^2)^L * evalPair b r p := by
  induction p with
  | nil => simp [liftPair,Formula.real,value,evalPair]
  | cons w p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    have hh := monomial b r t hb hr w.2.1 w.2.2 L hp.1
    simp only [liftPair,Formula.real,power_real,value,Int.cast_zero,Int.cast_one,Int.cast_neg,
      zero_mul,mul_zero,zero_add,add_zero,evalPair,ih hp.2]
    norm_num1 at *
    convert congrArg (fun z : ℝ => (w.1 : ℝ)*z + (1+t^2)^L*evalPair b r p) hh using 1 <;> ring

theorem coordinate (b r : ℝ) (hb : 0<b) (hb1 : b<1) (hr : 0<r) (h : r^2=1-b^2) :
    let t := b/(1+r)
    0<t ∧ t<1 ∧ b*(1+t^2)=2*t ∧ r*(1+t^2)=1-t^2 := by
  have hn : 0<1+r := by linarith
  refine ⟨div_pos hb hn,(div_lt_one hn).2 (by linarith),?_,?_⟩
  · field_simp [hn.ne']; linear_combination (b*(1+r))*h
  · field_simp [hn.ne']; linear_combination (1+r)*h

end Input2ExceptionalChart

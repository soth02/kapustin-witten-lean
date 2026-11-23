import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace Input2IntervalPolynomial

noncomputable def value (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + x * value x cs

noncomputable def plus : List ℤ → List ℤ → List ℤ
  | [] => fun ys => ys
  | x :: xs => fun zs => List.casesOn zs (x :: xs) (fun y ys => (x + y) :: plus xs ys)

noncomputable def scale (a : ℤ) (p : List ℤ) := p.map (a * ·)
noncomputable def linear (a b : ℤ) (p : List ℤ) := plus (scale a p) (0 :: scale b p)

theorem value_plus (x : ℝ) (p q : List ℤ) :
    value x (plus p q) = value x p + value x q := by
  induction p generalizing q with
  | nil => simp [plus,value]
  | cons c p ih =>
    cases q with
    | nil => simp [plus,value]
    | cons d q => simp only [plus, value, Int.cast_add, ih]; ring

theorem value_scale (x : ℝ) (a : ℤ) (p : List ℤ) :
    value x (scale a p) = (a : ℝ) * value x p := by
  induction p with
  | nil => simp [scale,value]
  | cons c p ih =>
    change ((a*c : ℤ) : ℝ) + x*value x (scale a p) = _
    rw [ih,Int.cast_mul,value]
    ring

private theorem value_linear (x : ℝ) (a b : ℤ) (p : List ℤ) :
    value x (linear a b p) = ((a : ℝ) + b*x) * value x p := by
  rw [linear,value_plus,value,value_scale,value_scale]
  push_cast
  ring

/-- Homogenize a polynomial under the substitution t=(a+b*z)/(m+m*z). -/
noncomputable def transform (a b m : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | c :: cs =>
    let u := transform a b m cs
    let d := linear m m u.2
    (plus (scale c d) (linear a b u.1), d)

private theorem homogeneous (a b m : ℤ) (p : List ℤ) (t z : ℝ)
    (he : (a : ℝ) + b*z = t*((m : ℝ) + m*z)) :
    value z (transform a b m p).1 = value t p * value z (transform a b m p).2 ∧
    value z (transform a b m p).2 = ((m : ℝ) + m*z)^p.length := by
  induction p with
  | nil => simp [transform,value]
  | cons c p ih =>
    simp only [transform,value_plus,value_scale,value_linear,value,List.length_cons,pow_succ]
    constructor
    · rw [ih.1,he]; ring
    · rw [ih.2]; ring

noncomputable def positive : List ℤ → Bool
  | [] => false
  | c :: cs => decide (0 < c) && cs.all fun k => decide (0 ≤ k)

private theorem value_nonneg (p : List ℤ) (z : ℝ) (hz : 0 ≤ z)
    (hp : (p.all fun k => decide (0 ≤ k)) = true) : 0 ≤ value z p := by
  induction p with
  | nil => simp [value]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact add_nonneg (Int.cast_nonneg.mpr hp.1) (mul_nonneg hz (ih hp.2))

private theorem value_positive (p : List ℤ) (z : ℝ) (hz : 0 ≤ z)
    (hp : positive p = true) : 0 < value z p := by
  cases p with
  | nil => simp [positive] at hp
  | cons c cs =>
    simp only [positive, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr hp.1) (mul_nonneg hz (value_nonneg cs z hz hp.2))

theorem on_cell (a b m : ℤ) (p : List ℤ)
    (hm : 0 < m) (cert : positive (transform a b m p).1 = true)
    (t : ℝ) (hlo : (a : ℝ) ≤ m*t) (hhi : (m : ℝ)*t < b) : 0 < value t p := by
  let z := ((m : ℝ)*t-a)/(b-m*t)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi.le)
  have hden : 0 < (b : ℝ)-m*t := sub_pos.mpr hhi
  have he : (a : ℝ) + b*z = t*((m : ℝ)+m*z) := by dsimp [z]; field_simp [ne_of_gt hden]; ring
  obtain ⟨hv,hd⟩ := homogeneous a b m p t z he
  have hpos := value_positive _ z hz cert
  rw [hv,hd] at hpos
  have hm' : 0 < (m : ℝ) := Int.cast_pos.mpr hm
  exact pos_of_mul_pos_left hpos (pow_nonneg (add_nonneg hm'.le (mul_nonneg hm'.le hz)) _)

end Input2IntervalPolynomial

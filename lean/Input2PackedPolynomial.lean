import Input2IntervalPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
namespace Input2IntervalPolynomial

/-- Integer evaluation and the sum of the absolute values of the coefficients. -/
noncomputable def integerValue (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: p => c + x * integerValue x p

noncomputable def sizeBound : List ℤ → ℤ
  | [] => 0
  | c :: p => |c| + sizeBound p

theorem size_nonneg (p : List ℤ) : 0 ≤ sizeBound p := by
  induction p with
  | nil => rfl
  | cons c p h => exact add_nonneg (abs_nonneg c) h

private theorem plus_length (p q : List ℤ) : (plus p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons c p ih =>
    cases q with
    | nil => simp [plus]
    | cons d q => simp [plus, ih, Nat.succ_max_succ]

private theorem linear_length (a b : ℤ) (p : List ℤ) : (linear a b p).length = p.length+1 := by
  simp [linear, plus_length, scale]

private theorem transform_lengths (a b m : ℤ) (p : List ℤ) :
    (transform a b m p).1.length ≤ p.length+1 ∧ (transform a b m p).2.length = p.length+1 ∧
    (p ≠ [] → (transform a b m p).1.length = p.length+1) := by
  induction p with
  | nil => simp [transform]
  | cons c p ih =>
    have hp := ih.1
    simp only [transform,plus_length,scale,List.length_map,linear_length,List.length_cons,ih.2.1]
    simp [max_eq_left (Nat.add_le_add_right hp 1)]

theorem laws_plus (x : ℤ) (p q : List ℤ) :
    integerValue x (plus p q) = integerValue x p + integerValue x q ∧
    sizeBound (plus p q) ≤ sizeBound p + sizeBound q := by
  induction p generalizing q with
  | nil => simp [plus,integerValue,sizeBound]
  | cons c p ih =>
    cases q with
    | nil => simp [plus,integerValue,sizeBound]
    | cons d q =>
      simp only [plus,integerValue,sizeBound]
      obtain ⟨e,h⟩ := ih q
      constructor
      · rw [e]; ring
      · linarith only [h,abs_add c d]

theorem laws_scale (x a : ℤ) (p : List ℤ) :
    integerValue x (scale a p) = a*integerValue x p ∧ sizeBound (scale a p) = |a| * sizeBound p := by
  induction p with
  | nil => simp [scale,integerValue,sizeBound]
  | cons c p ih =>
    change (a*c + x*integerValue x (scale a p) = _) ∧ (|a*c|+sizeBound (scale a p) = _)
    simp only [integerValue,sizeBound, ih.1, ih.2, abs_mul]; constructor <;> ring

private theorem laws_linear (x a b : ℤ) (p : List ℤ) :
    integerValue x (linear a b p) = (a+b*x) * integerValue x p ∧
    sizeBound (linear a b p) ≤ (|a|+|b|)*sizeBound p := by
  have h := laws_plus x (scale a p) (0 :: scale b p)
  have q := laws_scale x a p
  have r := laws_scale x b p
  simp only [integerValue,sizeBound,abs_zero,zero_add,q.1,q.2,r.1,r.2] at h
  change (_ = _) ∧ (_ ≤ _)
  constructor
  · unfold linear; rw [h.1]; ring
  · unfold linear; rw [add_mul]; exact h.2

/-- The two scalar recurrences avoid constructing the transformed coefficient table. -/
noncomputable def pairAt (n d : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0,1)
  | c :: cs =>
    let u := pairAt n d cs
    let w := d*u.2
    (c*w+n*u.1,w)

noncomputable def boundAt (n d : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0,1)
  | c :: cs =>
    let u := boundAt n d cs
    let w := d*u.2
    (|c| * w+n*u.1,w)

private theorem transform_integers (a b m x : ℤ) (p : List ℤ) :
    integerValue x (transform a b m p).1 = (pairAt (a+b*x) (m+m*x) p).1 ∧
    integerValue x (transform a b m p).2 = (pairAt (a+b*x) (m+m*x) p).2 := by
  induction p with
  | nil => simp [transform,pairAt,integerValue]
  | cons c p ih =>
    simp only [transform,pairAt,(laws_plus x _ _).1,(laws_scale x _ _).1,(laws_linear x _ _ _).1,ih, and_self]

private theorem transform_bounds (a b m : ℤ) (p : List ℤ) :
    sizeBound (transform a b m p).1 ≤ (boundAt (|a|+|b|) (|m|+|m|) p).1 ∧
    sizeBound (transform a b m p).2 ≤ (boundAt (|a|+|b|) (|m|+|m|) p).2 := by
  induction p with
  | nil => simp [transform,boundAt,sizeBound]
  | cons c p ih =>
    let v := (transform a b m p).1
    let w := (transform a b m p).2
    let D := linear m m w
    have hd := (laws_linear 0 m m w).2.trans
      (mul_le_mul_of_nonneg_left ih.2 (add_nonneg (abs_nonneg m) (abs_nonneg m)))
    have hn := (laws_linear 0 a b v).2.trans
      (mul_le_mul_of_nonneg_left ih.1 (add_nonneg (abs_nonneg a) (abs_nonneg b)))
    have hs := (laws_plus 0 (scale c D) (linear a b v)).2
    rw [(laws_scale 0 c D).2] at hs
    exact ⟨hs.trans (add_le_add (mul_le_mul_of_nonneg_left hd (abs_nonneg c)) hn),hd⟩

/-- Base larger than the combined absolute coefficient sums makes integer evaluation injective. -/
theorem packed_injective (B : ℤ) (p q : List ℤ) (hl : p.length=q.length)
    (hb : sizeBound p + sizeBound q < B) (he : integerValue B p = integerValue B q) : p=q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons c p ih =>
    cases q with
    | nil => simp at hl
    | cons d q =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      change |c|+sizeBound p+(|d|+sizeBound q)<B at hb
      change c+B*integerValue B p = d+B*integerValue B q at he
      have hsp := size_nonneg p
      have hsq := size_nonneg q
      have hB : 0 ≤ B := by linarith [abs_nonneg c,abs_nonneg d]
      have ht : integerValue B p = integerValue B q := by
        by_contra h
        rcases lt_or_gt_of_ne h with lt | gt
        · have h1 : integerValue B p+1 ≤ integerValue B q := by omega
          have h2 := mul_le_mul_of_nonneg_left h1 hB
          rw [mul_add,mul_one] at h2
          linarith [le_abs_self c,neg_le_abs d]
        · have h1 : integerValue B q+1 ≤ integerValue B p := by omega
          have h2 := mul_le_mul_of_nonneg_left h1 hB
          rw [mul_add,mul_one] at h2
          linarith [le_abs_self d,neg_le_abs c]
      have hcd : c=d := by rw [ht] at he; linarith
      rw [hcd,ih q hl (by linarith [abs_nonneg c,abs_nonneg d]) ht]

theorem packed_certificate (a b m B : ℤ) (p v : List ℤ) (hp : p ≠ [])
    (hlen : v.length=p.length+1)
    (hsize : (boundAt (|a|+|b|) (|m|+|m|) p).1 + sizeBound v < B)
    (hvalue : (pairAt (a+b*B) (m+m*B) p).1 = integerValue B v) (hv : positive v = true) :
    positive (transform a b m p).1 = true := by
  have hlen' := (transform_lengths a b m p).2.2 hp
  have eq := packed_injective B (transform a b m p).1 v (hlen'.trans hlen.symm)
    (lt_of_le_of_lt (add_le_add_right (transform_bounds a b m p).1 _) hsize)
    ((transform_integers a b m B p).1.trans hvalue)
  rw [eq]
  exact hv

end Input2IntervalPolynomial

import Input2PackedPolynomial

set_option autoImplicit false
namespace Input2IntervalPolynomial

private theorem zeros (n : ℕ) (x : ℤ) (t : ℝ) :
    integerValue x (List.replicate n 0) = 0 ∧ sizeBound (List.replicate n 0) = 0 ∧
    value t (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp [sizeBound,integerValue,value]
  | succ n ih => simp [List.replicate_succ,sizeBound,integerValue,value,ih]

private theorem padding (p : List ℤ) (n : ℕ) (x : ℤ) (t : ℝ) :
    integerValue x (p ++ List.replicate n 0) = integerValue x p ∧
    sizeBound (p ++ List.replicate n 0) = sizeBound p ∧
    value t (p ++ List.replicate n 0) = value t p := by
  induction p with
  | nil => simpa only [List.nil_append,integerValue,sizeBound,value] using zeros n x t
  | cons c p ih => simp [integerValue,sizeBound,value,ih]

private theorem real_eq (B : ℤ) (p q : List ℤ)
    (hb : sizeBound p+sizeBound q<B) (he : integerValue B p=integerValue B q) (t : ℝ) :
    value t p = value t q := by
  have l := padding p q.length B t
  have r := padding q p.length B t
  have h := packed_injective B (p++List.replicate q.length 0) (q++List.replicate p.length 0)
    (by simp [Nat.add_comm]) (by rwa [l.2.1,r.2.1]) (by rwa [l.1,r.1])
  exact l.2.2.symm.trans ((congrArg (value t) h).trans r.2.2)

noncomputable def convolution : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: p, q => plus (scale c q) (0 :: convolution p q)

private theorem convolution_spec (p q : List ℤ) (B : ℤ) (t : ℝ) :
    integerValue B (convolution p q) = integerValue B p * integerValue B q ∧
    sizeBound (convolution p q) ≤ sizeBound p * sizeBound q ∧
    value t (convolution p q) = value t p * value t q := by
  induction p with
  | nil => simp [convolution,integerValue,sizeBound,value]
  | cons c p ih =>
    have h := (laws_plus B (scale c q) (0 :: convolution p q)).2
    have hs := (laws_scale B c q).2
    simp only [sizeBound,abs_zero,zero_add,hs] at h
    simp only [convolution,(laws_plus B _ _).1,(laws_scale B _ _).1,integerValue,value_plus,
      value_scale,value,sizeBound,Int.cast_zero,zero_add, ih.1,ih.2.2]
    refine ⟨by ring, ?_, by ring⟩
    rw [add_mul]
    exact h.trans (add_le_add_left ih.2.1 _)

/-- A finite integer expression in a single polynomial variable. -/
inductive Formula where
  | lit (p : List ℤ)
  | plus (a b : Formula)
  | times (a b : Formula)
  | neg (a : Formula)

namespace Formula
noncomputable def real (t : ℝ) : Formula → ℝ
  | .lit p => value t p
  | .plus a b => real t a + real t b
  | .times a b => real t a * real t b
  | .neg a => -real t a

noncomputable def int (B : ℤ) : Formula → ℤ
  | .lit p => integerValue B p
  | .plus a b => int B a + int B b
  | .times a b => int B a * int B b
  | .neg a => -int B a

noncomputable def bound : Formula → ℤ
  | .lit p => sizeBound p
  | .plus a b => bound a + bound b
  | .times a b => bound a * bound b
  | .neg a => bound a

private noncomputable def expand : Formula → List ℤ
  | .lit p => p
  | .plus a b => Input2IntervalPolynomial.plus (expand a) (expand b)
  | .times a b => convolution (expand a) (expand b)
  | .neg a => scale (-1) (expand a)

private theorem expand_spec (f : Formula) (B : ℤ) (t : ℝ) :
    integerValue B (expand f) = int B f ∧ sizeBound (expand f) ≤ bound f ∧
    value t (expand f) = real t f := by
  induction f with
  | lit p => exact ⟨rfl,le_rfl,rfl⟩
  | plus a b ha hb =>
    have h := laws_plus B (expand a) (expand b)
    exact ⟨h.1.trans (congrArg₂ (· + ·) ha.1 hb.1), h.2.trans (add_le_add ha.2.1 hb.2.1),
      (value_plus t _ _).trans (congrArg₂ (· + ·) ha.2.2 hb.2.2)⟩
  | times a b ha hb =>
    have h := convolution_spec (expand a) (expand b) B t
    exact ⟨h.1.trans (congrArg₂ (· * ·) ha.1 hb.1),
      h.2.1.trans (mul_le_mul ha.2.1 hb.2.1 (size_nonneg _) ((size_nonneg _).trans ha.2.1)),
      h.2.2.trans (congrArg₂ (· * ·) ha.2.2 hb.2.2)⟩
  | neg a ha =>
    simp only [expand,int,bound,real,(laws_scale B (-1) _).1,(laws_scale B (-1) _).2,value_scale]
    norm_num [ha.1,ha.2.2,ha.2.1]

theorem identity (f g : Formula) (B : ℤ) (hs : bound f+bound g<B) (hv : int B f=int B g) (t : ℝ) :
    real t f = real t g := by
  have l := expand_spec f B t
  have r := expand_spec g B t
  exact l.2.2.symm.trans ((real_eq B _ _ (lt_of_le_of_lt (add_le_add l.2.1 r.2.1) hs)
    (l.1.trans (hv.trans r.1.symm)) t).trans r.2.2)

end Formula
end Input2IntervalPolynomial

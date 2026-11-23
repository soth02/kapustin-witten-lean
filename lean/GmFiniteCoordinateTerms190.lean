import GmFiniteCoordinateLeaves190
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Ring.List
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
namespace GmFiniteCoordinateCertificate190
structure Term where
  c : ℤ
  k : ℕ
  p : ℕ
  q : ℕ
  s : ℕ
  h1 : ℕ
  h2 : ℕ
noncomputable def children (m : ℕ) (e : Term) : List Term :=
  [{e with k := e.k + 1, p := e.p + 1}] ++
  (if 0 < e.p then [{e with c := e.c * (e.p : ℤ), p := e.p - 1}] else []) ++
  (if 0 < e.q then
    [{e with c := e.c * (e.q : ℤ), q := e.q - 1, h1 := e.h1 + 1}] else []) ++
  (if 0 < e.s then
    [{e with c := e.c * (e.s : ℤ), s := e.s - 1, h2 := e.h2 + 1}] else []) ++
  [{e with c := -e.c * ((m - e.k + e.p + e.q + e.s : ℕ) : ℤ), p := e.p + 1}]
noncomputable def terms (q0 s0 : ℕ) : ℕ → List Term
  | 0 => [⟨1,0,0,q0,s0,0,0⟩]
  | m+1 => (terms q0 s0 m).flatMap (children m)
noncomputable def Valid (q0 s0 m : ℕ) (e : Term) : Prop :=
  e.k ≤ m ∧ e.p + e.q + e.s ≤ m + q0 + s0 ∧
    e.q + e.h1 = q0 ∧ e.s + e.h2 = s0
noncomputable def mass (L : List Term) : ℕ := (L.map (fun e => e.c.natAbs)).sum
noncomputable def C (m : ℕ) : ℕ := ∏ j ∈ Finset.range m, (3*j+5)

theorem child_valid (q0 s0 m : ℕ) (e d : Term)
    (he : Valid q0 s0 m e) (hd : d ∈ children m e) :
    Valid q0 s0 (m+1) d := by
  rcases e with ⟨c,k,p,q,s,h1,h2⟩
  simp only [Valid] at he
  unfold children at hd
  split_ifs at hd <;> simp only [List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc] at hd
  all_goals rcases hd with hd | hd | hd | hd | hd <;> subst_vars <;> simp_all [Valid] <;> omega

theorem terms_valid (q0 s0 m : ℕ) (e : Term) (he : e ∈ terms q0 s0 m) :
    Valid q0 s0 m e := by
  induction m generalizing e with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    simp [Valid]
  | succ m ih =>
    simp only [terms, List.mem_flatMap] at he
    obtain ⟨d,hd,he⟩ := he
    exact child_valid q0 s0 m d e (ih d hd) he

theorem children_mass (m : ℕ) (e : Term) :
    mass (children m e) = e.c.natAbs * (1 + (m-e.k) + 2*(e.p+e.q+e.s)) := by
  unfold children mass
  split_ifs <;> simp only [List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Int.natAbs_mul,
    Int.natAbs_neg, Int.natAbs_natCast, add_zero]
  all_goals try simp_all only [not_lt, Nat.le_zero]
  all_goals ring

theorem child_mass_bound (q0 s0 m : ℕ) (hQ : q0+s0 ≤ 2)
    (e : Term) (he : Valid q0 s0 m e) :
    mass (children m e) ≤ e.c.natAbs * (3*m+5) := by
  rw [children_mass]
  apply Nat.mul_le_mul_left
  obtain ⟨hk,hd,_,_⟩ := he
  omega

theorem mass_flatMap (L : List Term) (m : ℕ) :
    mass (L.flatMap (children m)) = (L.map (fun e => mass (children m e))).sum := by
  induction L with
  | nil => simp [mass]
  | cons e L ih =>
    simp [mass, List.map_append, List.sum_append] at *
    exact ih

theorem terms_mass (q0 s0 m : ℕ) (hQ : q0+s0 ≤ 2) :
    mass (terms q0 s0 m) ≤ C m := by
  induction m with
  | zero => simp [terms,mass,C]
  | succ m ih =>
    rw [terms, mass_flatMap]
    calc
      _ ≤ ((terms q0 s0 m).map (fun e => e.c.natAbs * (3*m+5))).sum := by
        apply List.sum_le_sum
        intro e he
        exact child_mass_bound q0 s0 m hQ e (terms_valid q0 s0 m e he)
      _ = mass (terms q0 s0 m) * (3*m+5) := by simp [mass, List.sum_map_mul_right]
      _ ≤ C m * (3*m+5) := Nat.mul_le_mul_right _ ih
      _ = C (m+1) := by simp [C, Finset.prod_range_succ]
end GmFiniteCoordinateCertificate190

/- oneshot-016 block join (written once; not generated). A square data matrix Q whose entries are
   zero polynomials between different blocks of an index list partition of 0..m-1 has a
   nonnegative quadratic form at t once every diagonal block ext Q B has one. For concrete data
   the two premises offOK and the permutation are decided by the kernel. -/
import B016Sound

set_option autoImplicit false
open Finset

namespace B016
open B557

/-- For each block B and every later block: entries (i,j) and (j,i) are zero polynomials. -/
noncomputable def offOK (Q : Raw3) : List (List Nat) → Bool
  | [] => true
  | B :: Bs => (B.all fun i => Bs.flatten.all fun j =>
      allZero (pget Q i j) && allZero (pget Q j i)) && offOK Q Bs

/-- Double sum over two index lists. -/
noncomputable def lsum2 (f : Nat → Nat → ℝ) (L1 L2 : List Nat) : ℝ :=
  (L1.map fun i => (L2.map fun j => f i j).sum).sum

theorem lsum2_append_left (f : Nat → Nat → ℝ) (A B L : List Nat) :
    lsum2 f (A ++ B) L = lsum2 f A L + lsum2 f B L := by
  simp only [lsum2, List.map_append, List.sum_append]

theorem lsum2_append_right (f : Nat → Nat → ℝ) (L A B : List Nat) :
    lsum2 f L (A ++ B) = lsum2 f L A + lsum2 f L B := by
  induction L with
  | nil => simp [lsum2]
  | cons i L ih =>
    simp only [lsum2, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢
    rw [ih]; ring

theorem lsum2_eq_zero (f : Nat → Nat → ℝ) (A B : List Nat)
    (h : ∀ i ∈ A, ∀ j ∈ B, f i j = 0) : lsum2 f A B = 0 := by
  unfold lsum2
  apply List.sum_eq_zero
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  apply List.sum_eq_zero
  intro z hz
  rw [List.mem_map] at hz
  obtain ⟨j, hj, rfl⟩ := hz
  exact h i hi j hj

theorem lsum2_perm (f : Nat → Nat → ℝ) {A A' B B' : List Nat} (hA : A.Perm A') (hB : B.Perm B') :
    lsum2 f A B = lsum2 f A' B' := by
  unfold lsum2
  rw [(hA.map _).sum_eq]
  congr 1
  apply List.map_congr_left
  intro i _
  exact (hB.map _).sum_eq

theorem lsum2_flatten (Q : Raw3) (t : ℝ) (xs : Nat → ℝ) :
    ∀ Bs : List (List Nat), offOK Q Bs = true →
      lsum2 (fun i j => pev (pget Q i j) t * xs i * xs j) Bs.flatten Bs.flatten
        = (Bs.map fun B => lsum2 (fun i j => pev (pget Q i j) t * xs i * xs j) B B).sum
  | [], _ => by simp [lsum2]
  | B :: Bs, h => by
    simp only [offOK, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hB, hrest⟩ := h
    have z1 : lsum2 (fun i j => pev (pget Q i j) t * xs i * xs j) B Bs.flatten = 0 :=
      lsum2_eq_zero _ _ _ (fun i hi j hj => by
        simp only [pev_allZero _ (hB i hi j hj).1 t, zero_mul])
    have z2 : lsum2 (fun i j => pev (pget Q i j) t * xs i * xs j) Bs.flatten B = 0 :=
      lsum2_eq_zero _ _ _ (fun j hj i hi => by
        simp only [pev_allZero _ (hB i hi j hj).2 t, zero_mul])
    rw [List.flatten_cons, lsum2_append_left, lsum2_append_right, lsum2_append_right, z1, z2,
      lsum2_flatten Q t xs Bs hrest, List.map_cons, List.sum_cons]
    ring

theorem fin_sum_range (F : Nat → ℝ) : ∀ n : Nat, ∑ i : Fin n, F i = ((List.range n).map F).sum
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append,
      ← fin_sum_range F n]
    simp

theorem list_sum_fin (G : Nat → ℝ) : ∀ (B : List Nat) (n : Nat), B.length = n →
    (B.map G).sum = ∑ a : Fin n, G (B.getD a 0)
  | [], n, h => by simp at h; subst h; simp
  | _ :: _, 0, h => by simp at h
  | b :: B, n + 1, h => by
    rw [List.map_cons, List.sum_cons, list_sum_fin G B n (by simpa using h), Fin.sum_univ_succ]
    simp

theorem pget_ext (Q : Raw3) (B : List Nat) (a b : Nat) (ha : a < B.length) (hb : b < B.length) :
    pget (ext Q B) a b = pget Q (B.getD a 0) (B.getD b 0) := by
  simp [pget, ext, List.getD_eq_getElem?_getD, ha, hb]

theorem lsum2_block (Q : Raw3) (t : ℝ) (xs : Nat → ℝ) (B : List Nat) :
    lsum2 (fun i j => pev (pget Q i j) t * xs i * xs j) B B
      = ∑ a : Fin B.length, ∑ b : Fin B.length,
          pev (pget (ext Q B) a b) t * xs (B.getD a 0) * xs (B.getD b 0) := by
  unfold lsum2
  rw [list_sum_fin _ B B.length rfl]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [list_sum_fin _ B B.length rfl]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [pget_ext Q B a b a.isLt b.isLt]

/-- Block join: off-block zeros (offOK) and a block partition of 0..m-1 turn block positivity
    at t into positivity of the full m x m quadratic form at t. -/
theorem join_psd (Q : Raw3) (Bs : List (List Nat)) (m : Nat)
    (hperm : Bs.flatten.Perm (List.range m)) (hoff : offOK Q Bs = true) (t : ℝ)
    (hblk : ∀ B ∈ Bs, ∀ y : Fin B.length → ℝ,
      0 ≤ ∑ a : Fin B.length, ∑ b : Fin B.length, pev (pget (ext Q B) a b) t * y a * y b)
    (x : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, pev (pget Q i j) t * x i * x j := by
  let xs : Nat → ℝ := fun i => if h : i < m then x ⟨i, h⟩ else 0
  have hx : ∀ i : Fin m, xs i = x i := fun i => by simp [xs, i.isLt]
  have e1 : ∑ i : Fin m, ∑ j : Fin m, pev (pget Q i j) t * x i * x j
      = lsum2 (fun i j => pev (pget Q i j) t * xs i * xs j) (List.range m) (List.range m) := by
    simp only [lsum2, ← fin_sum_range]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hx i, hx j]
  rw [e1, lsum2_perm _ hperm.symm hperm.symm, lsum2_flatten Q t xs Bs hoff]
  apply List.sum_nonneg
  intro v hv
  rw [List.mem_map] at hv
  obtain ⟨B, hB, rfl⟩ := hv
  rw [lsum2_block Q t xs B]
  exact hblk B hB (fun a => xs (B.getD a 0))

end B016

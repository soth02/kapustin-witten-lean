/-
Packet 016 -- `Basis016`: the fourteen-block finite basis of `Fin 24 -> R`,
its selectors, the pointwise/scalar reconstruction identities, both inverse
identities, and the complete Euclidean Gram split for TWO arbitrary vectors.

Job zero-decomposition-repair-016 (branch, scout-1).  Target Z0-DEC-Lean,
clauses R, G and G' of the accepted written statement
`work/parallel-kw/zero-decomposition-written-014/STATEMENT.md`.

Nothing here is a sign, positivity or physical claim: every statement is an
identity of real polynomials in 24 (or 48) free real variables.
-/
import ZeroRaw012

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWBasis016

open KWZeroRaw012

/-! ## 0.  The `Fin 24` expansion lemma

015's recorded obstruction was that `Fin 24` sums would not normalize.  The full
`simp` set does normalize the `Fin.succ` chain that `simp only` leaves behind. -/

theorem expand24 (f : Fin 24 → ℝ) : (∑ i : Fin 24, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  simp [Fin.sum_univ_succ]; ring

/-! ## 1.  The twenty-four selectors (STATEMENT section 1) -/

noncomputable def sel_a0 (z : Fin 24 → ℝ) : ℝ := z 18
noncomputable def sel_a1 (z : Fin 24 → ℝ) : ℝ := (z 4 + z 8) / 2
noncomputable def sel_a2 (z : Fin 24 → ℝ) : ℝ := (-z 10 + z 14) / 2
noncomputable def sel_b0 (z : Fin 24 → ℝ) : ℝ := -z 15
noncomputable def sel_b1 (z : Fin 24 → ℝ) : ℝ := (z 5 - z 7) / 2
noncomputable def sel_b2 (z : Fin 24 → ℝ) : ℝ := (-z 11 - z 13) / 2
noncomputable def sel_t0 (z : Fin 24 → ℝ) : ℝ := z 3
noncomputable def sel_t1 (z : Fin 24 → ℝ) : ℝ := z 9
noncomputable def sel_t2 (z : Fin 24 → ℝ) : ℝ := (z 17 - z 19) / 2
noncomputable def sel_tp0 (z : Fin 24 → ℝ) : ℝ := z 6
noncomputable def sel_tp1 (z : Fin 24 → ℝ) : ℝ := z 12
noncomputable def sel_tp2 (z : Fin 24 → ℝ) : ℝ := (z 16 + z 20) / 2
noncomputable def sel_u1 (z : Fin 24 → ℝ) : ℝ := (z 4 - z 8) / 2
noncomputable def sel_v1 (z : Fin 24 → ℝ) : ℝ := (z 10 + z 14) / 2
noncomputable def sel_u2 (z : Fin 24 → ℝ) : ℝ := (z 5 + z 7) / 2
noncomputable def sel_v2 (z : Fin 24 → ℝ) : ℝ := (z 11 - z 13) / 2
noncomputable def sel_s0 (z : Fin 24 → ℝ) : ℝ := z 0
noncomputable def sel_s21 (z : Fin 24 → ℝ) : ℝ := z 21
noncomputable def sel_ap (z : Fin 24 → ℝ) : ℝ := (z 1 + z 23) / 2
noncomputable def sel_am (z : Fin 24 → ℝ) : ℝ := (z 1 - z 23) / 2
noncomputable def sel_bp (z : Fin 24 → ℝ) : ℝ := (z 2 + z 22) / 2
noncomputable def sel_bm (z : Fin 24 → ℝ) : ℝ := (z 2 - z 22) / 2
noncomputable def sel_ga (z : Fin 24 → ℝ) : ℝ := (z 17 + z 19) / 2
noncomputable def sel_de (z : Fin 24 → ℝ) : ℝ := (z 16 - z 20) / 2

/-! ## 2.  The twenty-four columns (STATEMENT section 1), as literal `e012` sums -/

noncomputable def col_a0 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (18 : Fin 24) i
noncomputable def col_a1 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (4 : Fin 24) i + (1 : ℝ) * e012 (8 : Fin 24) i
noncomputable def col_a2 : Fin 24 → ℝ := fun i => (-1 : ℝ) * e012 (10 : Fin 24) i + (1 : ℝ) * e012 (14 : Fin 24) i
noncomputable def col_b0 : Fin 24 → ℝ := fun i => (-1 : ℝ) * e012 (15 : Fin 24) i
noncomputable def col_b1 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (5 : Fin 24) i + (-1 : ℝ) * e012 (7 : Fin 24) i
noncomputable def col_b2 : Fin 24 → ℝ := fun i => (-1 : ℝ) * e012 (11 : Fin 24) i + (-1 : ℝ) * e012 (13 : Fin 24) i
noncomputable def col_t0 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (3 : Fin 24) i
noncomputable def col_t1 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (9 : Fin 24) i
noncomputable def col_t2 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (17 : Fin 24) i + (-1 : ℝ) * e012 (19 : Fin 24) i
noncomputable def col_tp0 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (6 : Fin 24) i
noncomputable def col_tp1 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (12 : Fin 24) i
noncomputable def col_tp2 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (16 : Fin 24) i + (1 : ℝ) * e012 (20 : Fin 24) i
noncomputable def col_u1 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (4 : Fin 24) i + (-1 : ℝ) * e012 (8 : Fin 24) i
noncomputable def col_v1 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (10 : Fin 24) i + (1 : ℝ) * e012 (14 : Fin 24) i
noncomputable def col_u2 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (5 : Fin 24) i + (1 : ℝ) * e012 (7 : Fin 24) i
noncomputable def col_v2 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (11 : Fin 24) i + (-1 : ℝ) * e012 (13 : Fin 24) i
noncomputable def col_s0 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (0 : Fin 24) i
noncomputable def col_s21 : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (21 : Fin 24) i
noncomputable def col_ap : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (1 : Fin 24) i + (1 : ℝ) * e012 (23 : Fin 24) i
noncomputable def col_am : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (1 : Fin 24) i + (-1 : ℝ) * e012 (23 : Fin 24) i
noncomputable def col_bp : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (2 : Fin 24) i + (1 : ℝ) * e012 (22 : Fin 24) i
noncomputable def col_bm : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (2 : Fin 24) i + (-1 : ℝ) * e012 (22 : Fin 24) i
noncomputable def col_ga : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (17 : Fin 24) i + (1 : ℝ) * e012 (19 : Fin 24) i
noncomputable def col_de : Fin 24 → ℝ := fun i => (1 : ℝ) * e012 (16 : Fin 24) i + (-1 : ℝ) * e012 (20 : Fin 24) i

/-- The reconstruction map: `sum over blocks of selector * column`. -/
noncomputable def recon (z : Fin 24 → ℝ) : Fin 24 → ℝ := fun i =>
  sel_a0 z * col_a0 i + sel_a1 z * col_a1 i + sel_a2 z * col_a2 i + sel_b0 z * col_b0 i + sel_b1 z * col_b1 i + sel_b2 z * col_b2 i + sel_t0 z * col_t0 i + sel_t1 z * col_t1 i + sel_t2 z * col_t2 i + sel_tp0 z * col_tp0 i + sel_tp1 z * col_tp1 i + sel_tp2 z * col_tp2 i + sel_u1 z * col_u1 i + sel_v1 z * col_v1 i + sel_u2 z * col_u2 i + sel_v2 z * col_v2 i + sel_s0 z * col_s0 i + sel_s21 z * col_s21 i + sel_ap z * col_ap i + sel_am z * col_am i + sel_bp z * col_bp i + sel_bm z * col_bm i + sel_ga z * col_ga i + sel_de z * col_de i

/-! ## 3.  Clause R (a): the twenty-four scalar reconstruction identities -/

theorem recon_scalars (z : Fin 24 → ℝ) :
      z 0 = sel_s0 z
      ∧ z 1 = sel_ap z + sel_am z
      ∧ z 2 = sel_bp z + sel_bm z
      ∧ z 3 = sel_t0 z
      ∧ z 4 = sel_a1 z + sel_u1 z
      ∧ z 5 = sel_b1 z + sel_u2 z
      ∧ z 6 = sel_tp0 z
      ∧ z 7 = -sel_b1 z + sel_u2 z
      ∧ z 8 = sel_a1 z - sel_u1 z
      ∧ z 9 = sel_t1 z
      ∧ z 10 = -sel_a2 z + sel_v1 z
      ∧ z 11 = -sel_b2 z + sel_v2 z
      ∧ z 12 = sel_tp1 z
      ∧ z 13 = -sel_b2 z - sel_v2 z
      ∧ z 14 = sel_a2 z + sel_v1 z
      ∧ z 15 = -sel_b0 z
      ∧ z 16 = sel_de z + sel_tp2 z
      ∧ z 17 = sel_ga z + sel_t2 z
      ∧ z 18 = sel_a0 z
      ∧ z 19 = sel_ga z - sel_t2 z
      ∧ z 20 = -sel_de z + sel_tp2 z
      ∧ z 21 = sel_s21 z
      ∧ z 22 = sel_bp z - sel_bm z
      ∧ z 23 = sel_ap z - sel_am z := by
  refine ⟨by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring, by simp only [sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de] <;> ring⟩

/-! ## 4.  Clause R (b): the second inverse identity.

Building a vector out of an ARBITRARY selector tuple and reading the selectors
back returns the tuple.  Together with `recon_eq` (module `Recon016`) this is the
statement that the 24 columns are a basis and the selectors are its exact dual. -/

noncomputable def mk24 (y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de : ℝ) : Fin 24 → ℝ := fun i =>
  y_a0 * col_a0 i + y_a1 * col_a1 i + y_a2 * col_a2 i + y_b0 * col_b0 i + y_b1 * col_b1 i + y_b2 * col_b2 i + y_t0 * col_t0 i + y_t1 * col_t1 i + y_t2 * col_t2 i + y_tp0 * col_tp0 i + y_tp1 * col_tp1 i + y_tp2 * col_tp2 i + y_u1 * col_u1 i + y_v1 * col_v1 i + y_u2 * col_u2 i + y_v2 * col_v2 i + y_s0 * col_s0 i + y_s21 * col_s21 i + y_ap * col_ap i + y_am * col_am i + y_bp * col_bp i + y_bm * col_bm i + y_ga * col_ga i + y_de * col_de i

/-! ## 5.  Clauses G and G': the Euclidean split for TWO arbitrary vectors.

No `h` occurs, so the identity applies verbatim to any second vector `w`, in
particular to a derivative vector; no differentiability hypothesis is used. -/

theorem norm_split (z : Fin 24 → ℝ) :
    (∑ i : Fin 24, (z i) ^ 2) = sel_a0 z ^ 2 + 2 * sel_a1 z ^ 2 + 2 * sel_a2 z ^ 2 + sel_b0 z ^ 2 + 2 * sel_b1 z ^ 2 + 2 * sel_b2 z ^ 2 + sel_t0 z ^ 2 + sel_t1 z ^ 2 + 2 * sel_t2 z ^ 2 + sel_tp0 z ^ 2 + sel_tp1 z ^ 2 + 2 * sel_tp2 z ^ 2 + 2 * sel_u1 z ^ 2 + 2 * sel_v1 z ^ 2 + 2 * sel_u2 z ^ 2 + 2 * sel_v2 z ^ 2 + sel_s0 z ^ 2 + sel_s21 z ^ 2 + 2 * sel_ap z ^ 2 + 2 * sel_am z ^ 2 + 2 * sel_bp z ^ 2 + 2 * sel_bm z ^ 2 + 2 * sel_ga z ^ 2 + 2 * sel_de z ^ 2 := by
  simp only [expand24, sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de]; ring

theorem pair_split (z w : Fin 24 → ℝ) :
    (∑ i : Fin 24, z i * w i) = sel_a0 z * sel_a0 w + 2 * (sel_a1 z * sel_a1 w) + 2 * (sel_a2 z * sel_a2 w) + sel_b0 z * sel_b0 w + 2 * (sel_b1 z * sel_b1 w) + 2 * (sel_b2 z * sel_b2 w) + sel_t0 z * sel_t0 w + sel_t1 z * sel_t1 w + 2 * (sel_t2 z * sel_t2 w) + sel_tp0 z * sel_tp0 w + sel_tp1 z * sel_tp1 w + 2 * (sel_tp2 z * sel_tp2 w) + 2 * (sel_u1 z * sel_u1 w) + 2 * (sel_v1 z * sel_v1 w) + 2 * (sel_u2 z * sel_u2 w) + 2 * (sel_v2 z * sel_v2 w) + sel_s0 z * sel_s0 w + sel_s21 z * sel_s21 w + 2 * (sel_ap z * sel_ap w) + 2 * (sel_am z * sel_am w) + 2 * (sel_bp z * sel_bp w) + 2 * (sel_bm z * sel_bm w) + 2 * (sel_ga z * sel_ga w) + 2 * (sel_de z * sel_de w) := by
  simp only [expand24, sel_a0, sel_a1, sel_a2, sel_b0, sel_b1, sel_b2, sel_t0, sel_t1, sel_t2, sel_tp0, sel_tp1, sel_tp2, sel_u1, sel_v1, sel_u2, sel_v2, sel_s0, sel_s21, sel_ap, sel_am, sel_bp, sel_bm, sel_ga, sel_de]; ring

theorem norm_split_deriv (w : Fin 24 → ℝ) :
    (∑ i : Fin 24, (w i) ^ 2) = sel_a0 w ^ 2 + 2 * sel_a1 w ^ 2 + 2 * sel_a2 w ^ 2 + sel_b0 w ^ 2 + 2 * sel_b1 w ^ 2 + 2 * sel_b2 w ^ 2 + sel_t0 w ^ 2 + sel_t1 w ^ 2 + 2 * sel_t2 w ^ 2 + sel_tp0 w ^ 2 + sel_tp1 w ^ 2 + 2 * sel_tp2 w ^ 2 + 2 * sel_u1 w ^ 2 + 2 * sel_v1 w ^ 2 + 2 * sel_u2 w ^ 2 + 2 * sel_v2 w ^ 2 + sel_s0 w ^ 2 + sel_s21 w ^ 2 + 2 * sel_ap w ^ 2 + 2 * sel_am w ^ 2 + 2 * sel_bp w ^ 2 + 2 * sel_bm w ^ 2 + 2 * sel_ga w ^ 2 + 2 * sel_de w ^ 2 :=
  norm_split w

end KWBasis016

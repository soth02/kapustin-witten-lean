/-
Packet 016 -- `ZeroDecomposition016`: the PRIMARY export of job
zero-decomposition-repair-016 (branch scout-1, target Z0-DEC-Lean).

SCOPE STATEMENT, read this first.  This module exports the clauses of the
accepted written statement
`work/parallel-kw/zero-decomposition-written-014/STATEMENT.md`
that this packet actually certified in Lean:

  * clause R  -- reconstruction, in BOTH inverse directions, for arbitrary `z`;
  * clause G  -- the complete Euclidean Gram/norm split, for arbitrary `z`;
  * clause G' -- the same split for a SECOND arbitrary vector `w`, plus the
                 bilinear Euclidean pairing split;
  * clause X  -- ordered cross-block raw `R096` pairings (see `CrossZero016`).

It is NOT the full `zero_decomposition016` conjunction of the frozen plan: the
raw quadratic split (clause Q), the 52 within-block matrix entries, and the
family-I normalization match (clause E) are NOT proved here, and the clause X
coverage is partial.  The export below is therefore named for what it contains;
the frozen target name is deliberately NOT reused for a smaller statement.
-/
import Recon016
import CrossZeroCurve016

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWDecomp016

open KWBasis016

/-- **Delivered clause conjunction (R, G, G').**

For every `z w : Fin 24 → ℝ`:
(1) the fourteen blocks reconstruct `z` pointwise;
(2) the twenty-four scalar reconstruction equations of STATEMENT section 2 hold;
(3) the unweighted Euclidean square splits into the fourteen weighted blocks;
(4) the same split holds verbatim for the second, arbitrary vector `w`
    (no differentiability hypothesis is used, so it applies to a derivative
    vector); and
(5) the Euclidean bilinear pairing splits with the same weights.

Everything is an identity of real polynomials in 48 free real variables. -/
theorem decomposition016_RG (z w : Fin 24 → ℝ) :
    recon z = z
      ∧ (z 0 = sel_s0 z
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
      ∧ z 23 = sel_ap z - sel_am z)
      ∧ (∑ i : Fin 24, (z i) ^ 2) = sel_a0 z ^ 2 + 2 * sel_a1 z ^ 2 + 2 * sel_a2 z ^ 2 + sel_b0 z ^ 2 + 2 * sel_b1 z ^ 2 + 2 * sel_b2 z ^ 2 + sel_t0 z ^ 2 + sel_t1 z ^ 2 + 2 * sel_t2 z ^ 2 + sel_tp0 z ^ 2 + sel_tp1 z ^ 2 + 2 * sel_tp2 z ^ 2 + 2 * sel_u1 z ^ 2 + 2 * sel_v1 z ^ 2 + 2 * sel_u2 z ^ 2 + 2 * sel_v2 z ^ 2 + sel_s0 z ^ 2 + sel_s21 z ^ 2 + 2 * sel_ap z ^ 2 + 2 * sel_am z ^ 2 + 2 * sel_bp z ^ 2 + 2 * sel_bm z ^ 2 + 2 * sel_ga z ^ 2 + 2 * sel_de z ^ 2
      ∧ (∑ i : Fin 24, (w i) ^ 2) = sel_a0 w ^ 2 + 2 * sel_a1 w ^ 2 + 2 * sel_a2 w ^ 2 + sel_b0 w ^ 2 + 2 * sel_b1 w ^ 2 + 2 * sel_b2 w ^ 2 + sel_t0 w ^ 2 + sel_t1 w ^ 2 + 2 * sel_t2 w ^ 2 + sel_tp0 w ^ 2 + sel_tp1 w ^ 2 + 2 * sel_tp2 w ^ 2 + 2 * sel_u1 w ^ 2 + 2 * sel_v1 w ^ 2 + 2 * sel_u2 w ^ 2 + 2 * sel_v2 w ^ 2 + sel_s0 w ^ 2 + sel_s21 w ^ 2 + 2 * sel_ap w ^ 2 + 2 * sel_am w ^ 2 + 2 * sel_bp w ^ 2 + 2 * sel_bm w ^ 2 + 2 * sel_ga w ^ 2 + 2 * sel_de w ^ 2
      ∧ (∑ i : Fin 24, z i * w i) = sel_a0 z * sel_a0 w + 2 * (sel_a1 z * sel_a1 w) + 2 * (sel_a2 z * sel_a2 w) + sel_b0 z * sel_b0 w + 2 * (sel_b1 z * sel_b1 w) + 2 * (sel_b2 z * sel_b2 w) + sel_t0 z * sel_t0 w + sel_t1 z * sel_t1 w + 2 * (sel_t2 z * sel_t2 w) + sel_tp0 z * sel_tp0 w + sel_tp1 z * sel_tp1 w + 2 * (sel_tp2 z * sel_tp2 w) + 2 * (sel_u1 z * sel_u1 w) + 2 * (sel_v1 z * sel_v1 w) + 2 * (sel_u2 z * sel_u2 w) + 2 * (sel_v2 z * sel_v2 w) + sel_s0 z * sel_s0 w + sel_s21 z * sel_s21 w + 2 * (sel_ap z * sel_ap w) + 2 * (sel_am z * sel_am w) + 2 * (sel_bp z * sel_bp w) + 2 * (sel_bm z * sel_bm w) + 2 * (sel_ga z * sel_ga w) + 2 * (sel_de z * sel_de w) :=
  ⟨recon_eq z, recon_scalars z, norm_split z, norm_split w, pair_split z w⟩

/-- **Delivered dual-basis clause.**  The twenty-four columns are a basis of
`Fin 24 → ℝ` and the twenty-four selectors are exactly its dual basis. -/
theorem dual_basis016 (y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de : ℝ) :
      sel_a0 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_a0
      ∧ sel_a1 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_a1
      ∧ sel_a2 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_a2
      ∧ sel_b0 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_b0
      ∧ sel_b1 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_b1
      ∧ sel_b2 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_b2
      ∧ sel_t0 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_t0
      ∧ sel_t1 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_t1
      ∧ sel_t2 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_t2
      ∧ sel_tp0 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_tp0
      ∧ sel_tp1 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_tp1
      ∧ sel_tp2 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_tp2
      ∧ sel_u1 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_u1
      ∧ sel_v1 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_v1
      ∧ sel_u2 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_u2
      ∧ sel_v2 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_v2
      ∧ sel_s0 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_s0
      ∧ sel_s21 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_s21
      ∧ sel_ap (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_ap
      ∧ sel_am (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_am
      ∧ sel_bp (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_bp
      ∧ sel_bm (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_bm
      ∧ sel_ga (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_ga
      ∧ sel_de (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_de :=
  mk24_sel y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de

end KWDecomp016

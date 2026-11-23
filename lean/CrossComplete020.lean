/-
Job zero-cross-residual-020 -- `CrossComplete020`: the COMPLETE ordered
cross-block zero interface of clause X.

The fourteen blocks of the signed `Fin 24` column basis are

  {a0,a1,a2} {b0,b1,b2} {t0,t1,t2} {tp0,tp1,tp2} {u1,v1} {u2,v2}
  {s0} {s21} {ap} {am} {bp} {bm} {ga} {de}

so of the 24*23 = 552 ordered pairs of distinct columns, 28 lie inside a block
and 524 cross two different blocks.  This module combines

  * the 434 entry-level exports of the accepted `CrossZeroPairings016`,
  * the  58 curve exports of the accepted `CrossZeroCurve016`, and
  * the  32 residual exports of `CrossResidual020` (this job),

= 524 distinct ordered cross-block pairs, each supplied exactly once, into one
universally quantified statement over the two column indices.  The coverage is
exhaustive AND duplicate-free by construction: the case split below has one leaf
per ordered pair, each cross-block leaf is discharged by a DIFFERENT named
supplier and each same-block leaf is discharged from the hypothesis alone.

The conclusion carries no cross-block premise of its own: its only hypotheses
are the actual domain `0 < h < 1` and `blockOf c ≠ blockOf d`.
-/
import CrossResidual020

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWCrossComplete020

open KWZeroRaw012 KWPhysK2096 KWRawBlocks016 KWCrossZero016 KWCrossResidual020

/-- The 24 signed block columns, indexed, in the order of `Basis016.recon`. -/
noncomputable def colOf (i : Fin 24) : Fin 24 → ℝ :=
  match (i : ℕ) with
  | 0 => quad012 w18 w18 w18 w18 1 0 0 0
  | 1 => quad012 w4 w8 w4 w8 1 1 0 0
  | 2 => quad012 w10 w14 w10 w14 (-1) 1 0 0
  | 3 => quad012 w15 w15 w15 w15 (-1) 0 0 0
  | 4 => quad012 w5 w7 w5 w7 1 (-1) 0 0
  | 5 => quad012 w11 w13 w11 w13 (-1) (-1) 0 0
  | 6 => quad012 w3 w3 w3 w3 1 0 0 0
  | 7 => quad012 w9 w9 w9 w9 1 0 0 0
  | 8 => quad012 w17 w19 w17 w19 1 (-1) 0 0
  | 9 => quad012 w6 w6 w6 w6 1 0 0 0
  | 10 => quad012 w12 w12 w12 w12 1 0 0 0
  | 11 => quad012 w16 w20 w16 w20 1 1 0 0
  | 12 => quad012 w4 w8 w4 w8 1 (-1) 0 0
  | 13 => quad012 w10 w14 w10 w14 1 1 0 0
  | 14 => quad012 w5 w7 w5 w7 1 1 0 0
  | 15 => quad012 w11 w13 w11 w13 1 (-1) 0 0
  | 16 => quad012 w0 w0 w0 w0 1 0 0 0
  | 17 => quad012 w21 w21 w21 w21 1 0 0 0
  | 18 => quad012 w1 w23 w1 w23 1 1 0 0
  | 19 => quad012 w1 w23 w1 w23 1 (-1) 0 0
  | 20 => quad012 w2 w22 w2 w22 1 1 0 0
  | 21 => quad012 w2 w22 w2 w22 1 (-1) 0 0
  | 22 => quad012 w17 w19 w17 w19 1 1 0 0
  | 23 => quad012 w16 w20 w16 w20 1 (-1) 0 0
  | _ => quad012 w0 w0 w0 w0 0 0 0 0

/-- Which of the fourteen blocks each column belongs to. -/
def blockOf (i : Fin 24) : ℕ :=
  match (i : ℕ) with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 3
  | 10 => 3
  | 11 => 3
  | 12 => 4
  | 13 => 4
  | 14 => 5
  | 15 => 5
  | 16 => 6
  | 17 => 7
  | 18 => 8
  | 19 => 9
  | 20 => 10
  | 21 => 11
  | 22 => 12
  | 23 => 13
  | _ => 99

/-- **Complete ordered cross-block zero (clause X, all 524 ordered pairs).**

For the actual derivative-defined `R096` on the actual domain `0 < h < 1`, any
two signed basis columns lying in DIFFERENT blocks pair to zero under the raw
form `B012`, in BOTH orders. -/
theorem cross_complete020 (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (c d : Fin 24) (hcd : blockOf c ≠ blockOf d) :
    B012 h (colOf c) (colOf d) = 0 := by
  fin_cases c <;> fin_cases d
  · exact absurd rfl hcd  -- a0,a0 same block
  · exact absurd rfl hcd  -- a0,a1 same block
  · exact absurd rfl hcd  -- a0,a2 same block
  · exact crossX_a0_b0 h h0 h1  -- a0,b0
  · exact crossX_a0_b1 h h0 h1  -- a0,b1
  · exact crossX_a0_b2 h h0 h1  -- a0,b2
  · exact crossX_a0_t0 h h0 h1  -- a0,t0
  · exact crossX_a0_t1 h h0 h1  -- a0,t1
  · exact crossX_a0_t2 h h0 h1  -- a0,t2
  · exact crossX_a0_tp0 h h0 h1  -- a0,tp0
  · exact crossX_a0_tp1 h h0 h1  -- a0,tp1
  · exact crossX_a0_tp2 h h0 h1  -- a0,tp2
  · exact crossR_a0_u1 h h0 h1  -- a0,u1
  · exact crossC_a0_v1 h h0 h1  -- a0,v1
  · exact crossX_a0_u2 h h0 h1  -- a0,u2
  · exact crossX_a0_v2 h h0 h1  -- a0,v2
  · exact crossR_a0_s0 h h0 h1  -- a0,s0
  · exact crossX_a0_s21 h h0 h1  -- a0,s21
  · exact crossX_a0_ap h h0 h1  -- a0,ap
  · exact crossX_a0_am h h0 h1  -- a0,am
  · exact crossX_a0_bp h h0 h1  -- a0,bp
  · exact crossX_a0_bm h h0 h1  -- a0,bm
  · exact crossX_a0_ga h h0 h1  -- a0,ga
  · exact crossX_a0_de h h0 h1  -- a0,de
  · exact absurd rfl hcd  -- a1,a0 same block
  · exact absurd rfl hcd  -- a1,a1 same block
  · exact absurd rfl hcd  -- a1,a2 same block
  · exact crossX_a1_b0 h h0 h1  -- a1,b0
  · exact crossX_a1_b1 h h0 h1  -- a1,b1
  · exact crossX_a1_b2 h h0 h1  -- a1,b2
  · exact crossX_a1_t0 h h0 h1  -- a1,t0
  · exact crossX_a1_t1 h h0 h1  -- a1,t1
  · exact crossX_a1_t2 h h0 h1  -- a1,t2
  · exact crossX_a1_tp0 h h0 h1  -- a1,tp0
  · exact crossX_a1_tp1 h h0 h1  -- a1,tp1
  · exact crossX_a1_tp2 h h0 h1  -- a1,tp2
  · exact crossC_a1_u1 h h0 h1  -- a1,u1
  · exact crossC_a1_v1 h h0 h1  -- a1,v1
  · exact crossX_a1_u2 h h0 h1  -- a1,u2
  · exact crossX_a1_v2 h h0 h1  -- a1,v2
  · exact crossC_a1_s0 h h0 h1  -- a1,s0
  · exact crossX_a1_s21 h h0 h1  -- a1,s21
  · exact crossX_a1_ap h h0 h1  -- a1,ap
  · exact crossX_a1_am h h0 h1  -- a1,am
  · exact crossX_a1_bp h h0 h1  -- a1,bp
  · exact crossX_a1_bm h h0 h1  -- a1,bm
  · exact crossX_a1_ga h h0 h1  -- a1,ga
  · exact crossX_a1_de h h0 h1  -- a1,de
  · exact absurd rfl hcd  -- a2,a0 same block
  · exact absurd rfl hcd  -- a2,a1 same block
  · exact absurd rfl hcd  -- a2,a2 same block
  · exact crossX_a2_b0 h h0 h1  -- a2,b0
  · exact crossX_a2_b1 h h0 h1  -- a2,b1
  · exact crossX_a2_b2 h h0 h1  -- a2,b2
  · exact crossX_a2_t0 h h0 h1  -- a2,t0
  · exact crossX_a2_t1 h h0 h1  -- a2,t1
  · exact crossX_a2_t2 h h0 h1  -- a2,t2
  · exact crossX_a2_tp0 h h0 h1  -- a2,tp0
  · exact crossX_a2_tp1 h h0 h1  -- a2,tp1
  · exact crossX_a2_tp2 h h0 h1  -- a2,tp2
  · exact crossC_a2_u1 h h0 h1  -- a2,u1
  · exact crossC_a2_v1 h h0 h1  -- a2,v1
  · exact crossX_a2_u2 h h0 h1  -- a2,u2
  · exact crossX_a2_v2 h h0 h1  -- a2,v2
  · exact crossC_a2_s0 h h0 h1  -- a2,s0
  · exact crossX_a2_s21 h h0 h1  -- a2,s21
  · exact crossX_a2_ap h h0 h1  -- a2,ap
  · exact crossX_a2_am h h0 h1  -- a2,am
  · exact crossX_a2_bp h h0 h1  -- a2,bp
  · exact crossX_a2_bm h h0 h1  -- a2,bm
  · exact crossX_a2_ga h h0 h1  -- a2,ga
  · exact crossX_a2_de h h0 h1  -- a2,de
  · exact crossX_b0_a0 h h0 h1  -- b0,a0
  · exact crossX_b0_a1 h h0 h1  -- b0,a1
  · exact crossX_b0_a2 h h0 h1  -- b0,a2
  · exact absurd rfl hcd  -- b0,b0 same block
  · exact absurd rfl hcd  -- b0,b1 same block
  · exact absurd rfl hcd  -- b0,b2 same block
  · exact crossX_b0_t0 h h0 h1  -- b0,t0
  · exact crossX_b0_t1 h h0 h1  -- b0,t1
  · exact crossX_b0_t2 h h0 h1  -- b0,t2
  · exact crossX_b0_tp0 h h0 h1  -- b0,tp0
  · exact crossX_b0_tp1 h h0 h1  -- b0,tp1
  · exact crossX_b0_tp2 h h0 h1  -- b0,tp2
  · exact crossX_b0_u1 h h0 h1  -- b0,u1
  · exact crossX_b0_v1 h h0 h1  -- b0,v1
  · exact crossR_b0_u2 h h0 h1  -- b0,u2
  · exact crossR_b0_v2 h h0 h1  -- b0,v2
  · exact crossX_b0_s0 h h0 h1  -- b0,s0
  · exact crossR_b0_s21 h h0 h1  -- b0,s21
  · exact crossX_b0_ap h h0 h1  -- b0,ap
  · exact crossX_b0_am h h0 h1  -- b0,am
  · exact crossX_b0_bp h h0 h1  -- b0,bp
  · exact crossX_b0_bm h h0 h1  -- b0,bm
  · exact crossX_b0_ga h h0 h1  -- b0,ga
  · exact crossX_b0_de h h0 h1  -- b0,de
  · exact crossX_b1_a0 h h0 h1  -- b1,a0
  · exact crossX_b1_a1 h h0 h1  -- b1,a1
  · exact crossX_b1_a2 h h0 h1  -- b1,a2
  · exact absurd rfl hcd  -- b1,b0 same block
  · exact absurd rfl hcd  -- b1,b1 same block
  · exact absurd rfl hcd  -- b1,b2 same block
  · exact crossX_b1_t0 h h0 h1  -- b1,t0
  · exact crossX_b1_t1 h h0 h1  -- b1,t1
  · exact crossX_b1_t2 h h0 h1  -- b1,t2
  · exact crossX_b1_tp0 h h0 h1  -- b1,tp0
  · exact crossX_b1_tp1 h h0 h1  -- b1,tp1
  · exact crossX_b1_tp2 h h0 h1  -- b1,tp2
  · exact crossX_b1_u1 h h0 h1  -- b1,u1
  · exact crossX_b1_v1 h h0 h1  -- b1,v1
  · exact crossC_b1_u2 h h0 h1  -- b1,u2
  · exact crossC_b1_v2 h h0 h1  -- b1,v2
  · exact crossX_b1_s0 h h0 h1  -- b1,s0
  · exact crossC_b1_s21 h h0 h1  -- b1,s21
  · exact crossX_b1_ap h h0 h1  -- b1,ap
  · exact crossX_b1_am h h0 h1  -- b1,am
  · exact crossX_b1_bp h h0 h1  -- b1,bp
  · exact crossX_b1_bm h h0 h1  -- b1,bm
  · exact crossX_b1_ga h h0 h1  -- b1,ga
  · exact crossX_b1_de h h0 h1  -- b1,de
  · exact crossX_b2_a0 h h0 h1  -- b2,a0
  · exact crossX_b2_a1 h h0 h1  -- b2,a1
  · exact crossX_b2_a2 h h0 h1  -- b2,a2
  · exact absurd rfl hcd  -- b2,b0 same block
  · exact absurd rfl hcd  -- b2,b1 same block
  · exact absurd rfl hcd  -- b2,b2 same block
  · exact crossX_b2_t0 h h0 h1  -- b2,t0
  · exact crossX_b2_t1 h h0 h1  -- b2,t1
  · exact crossX_b2_t2 h h0 h1  -- b2,t2
  · exact crossX_b2_tp0 h h0 h1  -- b2,tp0
  · exact crossX_b2_tp1 h h0 h1  -- b2,tp1
  · exact crossX_b2_tp2 h h0 h1  -- b2,tp2
  · exact crossX_b2_u1 h h0 h1  -- b2,u1
  · exact crossX_b2_v1 h h0 h1  -- b2,v1
  · exact crossC_b2_u2 h h0 h1  -- b2,u2
  · exact crossC_b2_v2 h h0 h1  -- b2,v2
  · exact crossX_b2_s0 h h0 h1  -- b2,s0
  · exact crossC_b2_s21 h h0 h1  -- b2,s21
  · exact crossX_b2_ap h h0 h1  -- b2,ap
  · exact crossX_b2_am h h0 h1  -- b2,am
  · exact crossX_b2_bp h h0 h1  -- b2,bp
  · exact crossX_b2_bm h h0 h1  -- b2,bm
  · exact crossX_b2_ga h h0 h1  -- b2,ga
  · exact crossX_b2_de h h0 h1  -- b2,de
  · exact crossX_t0_a0 h h0 h1  -- t0,a0
  · exact crossX_t0_a1 h h0 h1  -- t0,a1
  · exact crossX_t0_a2 h h0 h1  -- t0,a2
  · exact crossX_t0_b0 h h0 h1  -- t0,b0
  · exact crossX_t0_b1 h h0 h1  -- t0,b1
  · exact crossX_t0_b2 h h0 h1  -- t0,b2
  · exact absurd rfl hcd  -- t0,t0 same block
  · exact absurd rfl hcd  -- t0,t1 same block
  · exact absurd rfl hcd  -- t0,t2 same block
  · exact crossX_t0_tp0 h h0 h1  -- t0,tp0
  · exact crossX_t0_tp1 h h0 h1  -- t0,tp1
  · exact crossX_t0_tp2 h h0 h1  -- t0,tp2
  · exact crossX_t0_u1 h h0 h1  -- t0,u1
  · exact crossX_t0_v1 h h0 h1  -- t0,v1
  · exact crossX_t0_u2 h h0 h1  -- t0,u2
  · exact crossX_t0_v2 h h0 h1  -- t0,v2
  · exact crossX_t0_s0 h h0 h1  -- t0,s0
  · exact crossX_t0_s21 h h0 h1  -- t0,s21
  · exact crossC_t0_ap h h0 h1  -- t0,ap
  · exact crossC_t0_am h h0 h1  -- t0,am
  · exact crossX_t0_bp h h0 h1  -- t0,bp
  · exact crossX_t0_bm h h0 h1  -- t0,bm
  · exact crossR_t0_ga h h0 h1  -- t0,ga
  · exact crossX_t0_de h h0 h1  -- t0,de
  · exact crossX_t1_a0 h h0 h1  -- t1,a0
  · exact crossX_t1_a1 h h0 h1  -- t1,a1
  · exact crossX_t1_a2 h h0 h1  -- t1,a2
  · exact crossX_t1_b0 h h0 h1  -- t1,b0
  · exact crossX_t1_b1 h h0 h1  -- t1,b1
  · exact crossX_t1_b2 h h0 h1  -- t1,b2
  · exact absurd rfl hcd  -- t1,t0 same block
  · exact absurd rfl hcd  -- t1,t1 same block
  · exact absurd rfl hcd  -- t1,t2 same block
  · exact crossX_t1_tp0 h h0 h1  -- t1,tp0
  · exact crossX_t1_tp1 h h0 h1  -- t1,tp1
  · exact crossX_t1_tp2 h h0 h1  -- t1,tp2
  · exact crossX_t1_u1 h h0 h1  -- t1,u1
  · exact crossX_t1_v1 h h0 h1  -- t1,v1
  · exact crossX_t1_u2 h h0 h1  -- t1,u2
  · exact crossX_t1_v2 h h0 h1  -- t1,v2
  · exact crossX_t1_s0 h h0 h1  -- t1,s0
  · exact crossX_t1_s21 h h0 h1  -- t1,s21
  · exact crossC_t1_ap h h0 h1  -- t1,ap
  · exact crossR_t1_am h h0 h1  -- t1,am
  · exact crossX_t1_bp h h0 h1  -- t1,bp
  · exact crossX_t1_bm h h0 h1  -- t1,bm
  · exact crossC_t1_ga h h0 h1  -- t1,ga
  · exact crossX_t1_de h h0 h1  -- t1,de
  · exact crossX_t2_a0 h h0 h1  -- t2,a0
  · exact crossX_t2_a1 h h0 h1  -- t2,a1
  · exact crossX_t2_a2 h h0 h1  -- t2,a2
  · exact crossX_t2_b0 h h0 h1  -- t2,b0
  · exact crossX_t2_b1 h h0 h1  -- t2,b1
  · exact crossX_t2_b2 h h0 h1  -- t2,b2
  · exact absurd rfl hcd  -- t2,t0 same block
  · exact absurd rfl hcd  -- t2,t1 same block
  · exact absurd rfl hcd  -- t2,t2 same block
  · exact crossX_t2_tp0 h h0 h1  -- t2,tp0
  · exact crossX_t2_tp1 h h0 h1  -- t2,tp1
  · exact crossX_t2_tp2 h h0 h1  -- t2,tp2
  · exact crossX_t2_u1 h h0 h1  -- t2,u1
  · exact crossX_t2_v1 h h0 h1  -- t2,v1
  · exact crossX_t2_u2 h h0 h1  -- t2,u2
  · exact crossX_t2_v2 h h0 h1  -- t2,v2
  · exact crossX_t2_s0 h h0 h1  -- t2,s0
  · exact crossX_t2_s21 h h0 h1  -- t2,s21
  · exact crossR_t2_ap h h0 h1  -- t2,ap
  · exact crossC_t2_am h h0 h1  -- t2,am
  · exact crossX_t2_bp h h0 h1  -- t2,bp
  · exact crossX_t2_bm h h0 h1  -- t2,bm
  · exact crossC_t2_ga h h0 h1  -- t2,ga
  · exact crossX_t2_de h h0 h1  -- t2,de
  · exact crossX_tp0_a0 h h0 h1  -- tp0,a0
  · exact crossX_tp0_a1 h h0 h1  -- tp0,a1
  · exact crossX_tp0_a2 h h0 h1  -- tp0,a2
  · exact crossX_tp0_b0 h h0 h1  -- tp0,b0
  · exact crossX_tp0_b1 h h0 h1  -- tp0,b1
  · exact crossX_tp0_b2 h h0 h1  -- tp0,b2
  · exact crossX_tp0_t0 h h0 h1  -- tp0,t0
  · exact crossX_tp0_t1 h h0 h1  -- tp0,t1
  · exact crossX_tp0_t2 h h0 h1  -- tp0,t2
  · exact absurd rfl hcd  -- tp0,tp0 same block
  · exact absurd rfl hcd  -- tp0,tp1 same block
  · exact absurd rfl hcd  -- tp0,tp2 same block
  · exact crossX_tp0_u1 h h0 h1  -- tp0,u1
  · exact crossX_tp0_v1 h h0 h1  -- tp0,v1
  · exact crossX_tp0_u2 h h0 h1  -- tp0,u2
  · exact crossX_tp0_v2 h h0 h1  -- tp0,v2
  · exact crossX_tp0_s0 h h0 h1  -- tp0,s0
  · exact crossX_tp0_s21 h h0 h1  -- tp0,s21
  · exact crossX_tp0_ap h h0 h1  -- tp0,ap
  · exact crossX_tp0_am h h0 h1  -- tp0,am
  · exact crossR_tp0_bp h h0 h1  -- tp0,bp
  · exact crossC_tp0_bm h h0 h1  -- tp0,bm
  · exact crossX_tp0_ga h h0 h1  -- tp0,ga
  · exact crossR_tp0_de h h0 h1  -- tp0,de
  · exact crossX_tp1_a0 h h0 h1  -- tp1,a0
  · exact crossX_tp1_a1 h h0 h1  -- tp1,a1
  · exact crossX_tp1_a2 h h0 h1  -- tp1,a2
  · exact crossX_tp1_b0 h h0 h1  -- tp1,b0
  · exact crossX_tp1_b1 h h0 h1  -- tp1,b1
  · exact crossX_tp1_b2 h h0 h1  -- tp1,b2
  · exact crossX_tp1_t0 h h0 h1  -- tp1,t0
  · exact crossX_tp1_t1 h h0 h1  -- tp1,t1
  · exact crossX_tp1_t2 h h0 h1  -- tp1,t2
  · exact absurd rfl hcd  -- tp1,tp0 same block
  · exact absurd rfl hcd  -- tp1,tp1 same block
  · exact absurd rfl hcd  -- tp1,tp2 same block
  · exact crossX_tp1_u1 h h0 h1  -- tp1,u1
  · exact crossX_tp1_v1 h h0 h1  -- tp1,v1
  · exact crossX_tp1_u2 h h0 h1  -- tp1,u2
  · exact crossX_tp1_v2 h h0 h1  -- tp1,v2
  · exact crossX_tp1_s0 h h0 h1  -- tp1,s0
  · exact crossX_tp1_s21 h h0 h1  -- tp1,s21
  · exact crossX_tp1_ap h h0 h1  -- tp1,ap
  · exact crossX_tp1_am h h0 h1  -- tp1,am
  · exact crossR_tp1_bp h h0 h1  -- tp1,bp
  · exact crossC_tp1_bm h h0 h1  -- tp1,bm
  · exact crossX_tp1_ga h h0 h1  -- tp1,ga
  · exact crossC_tp1_de h h0 h1  -- tp1,de
  · exact crossX_tp2_a0 h h0 h1  -- tp2,a0
  · exact crossX_tp2_a1 h h0 h1  -- tp2,a1
  · exact crossX_tp2_a2 h h0 h1  -- tp2,a2
  · exact crossX_tp2_b0 h h0 h1  -- tp2,b0
  · exact crossX_tp2_b1 h h0 h1  -- tp2,b1
  · exact crossX_tp2_b2 h h0 h1  -- tp2,b2
  · exact crossX_tp2_t0 h h0 h1  -- tp2,t0
  · exact crossX_tp2_t1 h h0 h1  -- tp2,t1
  · exact crossX_tp2_t2 h h0 h1  -- tp2,t2
  · exact absurd rfl hcd  -- tp2,tp0 same block
  · exact absurd rfl hcd  -- tp2,tp1 same block
  · exact absurd rfl hcd  -- tp2,tp2 same block
  · exact crossX_tp2_u1 h h0 h1  -- tp2,u1
  · exact crossX_tp2_v1 h h0 h1  -- tp2,v1
  · exact crossX_tp2_u2 h h0 h1  -- tp2,u2
  · exact crossX_tp2_v2 h h0 h1  -- tp2,v2
  · exact crossX_tp2_s0 h h0 h1  -- tp2,s0
  · exact crossX_tp2_s21 h h0 h1  -- tp2,s21
  · exact crossX_tp2_ap h h0 h1  -- tp2,ap
  · exact crossX_tp2_am h h0 h1  -- tp2,am
  · exact crossC_tp2_bp h h0 h1  -- tp2,bp
  · exact crossR_tp2_bm h h0 h1  -- tp2,bm
  · exact crossX_tp2_ga h h0 h1  -- tp2,ga
  · exact crossC_tp2_de h h0 h1  -- tp2,de
  · exact crossR_u1_a0 h h0 h1  -- u1,a0
  · exact crossC_u1_a1 h h0 h1  -- u1,a1
  · exact crossC_u1_a2 h h0 h1  -- u1,a2
  · exact crossX_u1_b0 h h0 h1  -- u1,b0
  · exact crossX_u1_b1 h h0 h1  -- u1,b1
  · exact crossX_u1_b2 h h0 h1  -- u1,b2
  · exact crossX_u1_t0 h h0 h1  -- u1,t0
  · exact crossX_u1_t1 h h0 h1  -- u1,t1
  · exact crossX_u1_t2 h h0 h1  -- u1,t2
  · exact crossX_u1_tp0 h h0 h1  -- u1,tp0
  · exact crossX_u1_tp1 h h0 h1  -- u1,tp1
  · exact crossX_u1_tp2 h h0 h1  -- u1,tp2
  · exact absurd rfl hcd  -- u1,u1 same block
  · exact absurd rfl hcd  -- u1,v1 same block
  · exact crossX_u1_u2 h h0 h1  -- u1,u2
  · exact crossX_u1_v2 h h0 h1  -- u1,v2
  · exact crossR_u1_s0 h h0 h1  -- u1,s0
  · exact crossX_u1_s21 h h0 h1  -- u1,s21
  · exact crossX_u1_ap h h0 h1  -- u1,ap
  · exact crossX_u1_am h h0 h1  -- u1,am
  · exact crossX_u1_bp h h0 h1  -- u1,bp
  · exact crossX_u1_bm h h0 h1  -- u1,bm
  · exact crossX_u1_ga h h0 h1  -- u1,ga
  · exact crossX_u1_de h h0 h1  -- u1,de
  · exact crossC_v1_a0 h h0 h1  -- v1,a0
  · exact crossC_v1_a1 h h0 h1  -- v1,a1
  · exact crossC_v1_a2 h h0 h1  -- v1,a2
  · exact crossX_v1_b0 h h0 h1  -- v1,b0
  · exact crossX_v1_b1 h h0 h1  -- v1,b1
  · exact crossX_v1_b2 h h0 h1  -- v1,b2
  · exact crossX_v1_t0 h h0 h1  -- v1,t0
  · exact crossX_v1_t1 h h0 h1  -- v1,t1
  · exact crossX_v1_t2 h h0 h1  -- v1,t2
  · exact crossX_v1_tp0 h h0 h1  -- v1,tp0
  · exact crossX_v1_tp1 h h0 h1  -- v1,tp1
  · exact crossX_v1_tp2 h h0 h1  -- v1,tp2
  · exact absurd rfl hcd  -- v1,u1 same block
  · exact absurd rfl hcd  -- v1,v1 same block
  · exact crossX_v1_u2 h h0 h1  -- v1,u2
  · exact crossX_v1_v2 h h0 h1  -- v1,v2
  · exact crossR_v1_s0 h h0 h1  -- v1,s0
  · exact crossX_v1_s21 h h0 h1  -- v1,s21
  · exact crossX_v1_ap h h0 h1  -- v1,ap
  · exact crossX_v1_am h h0 h1  -- v1,am
  · exact crossX_v1_bp h h0 h1  -- v1,bp
  · exact crossX_v1_bm h h0 h1  -- v1,bm
  · exact crossX_v1_ga h h0 h1  -- v1,ga
  · exact crossX_v1_de h h0 h1  -- v1,de
  · exact crossX_u2_a0 h h0 h1  -- u2,a0
  · exact crossX_u2_a1 h h0 h1  -- u2,a1
  · exact crossX_u2_a2 h h0 h1  -- u2,a2
  · exact crossR_u2_b0 h h0 h1  -- u2,b0
  · exact crossC_u2_b1 h h0 h1  -- u2,b1
  · exact crossC_u2_b2 h h0 h1  -- u2,b2
  · exact crossX_u2_t0 h h0 h1  -- u2,t0
  · exact crossX_u2_t1 h h0 h1  -- u2,t1
  · exact crossX_u2_t2 h h0 h1  -- u2,t2
  · exact crossX_u2_tp0 h h0 h1  -- u2,tp0
  · exact crossX_u2_tp1 h h0 h1  -- u2,tp1
  · exact crossX_u2_tp2 h h0 h1  -- u2,tp2
  · exact crossX_u2_u1 h h0 h1  -- u2,u1
  · exact crossX_u2_v1 h h0 h1  -- u2,v1
  · exact absurd rfl hcd  -- u2,u2 same block
  · exact absurd rfl hcd  -- u2,v2 same block
  · exact crossX_u2_s0 h h0 h1  -- u2,s0
  · exact crossR_u2_s21 h h0 h1  -- u2,s21
  · exact crossX_u2_ap h h0 h1  -- u2,ap
  · exact crossX_u2_am h h0 h1  -- u2,am
  · exact crossX_u2_bp h h0 h1  -- u2,bp
  · exact crossX_u2_bm h h0 h1  -- u2,bm
  · exact crossX_u2_ga h h0 h1  -- u2,ga
  · exact crossX_u2_de h h0 h1  -- u2,de
  · exact crossX_v2_a0 h h0 h1  -- v2,a0
  · exact crossX_v2_a1 h h0 h1  -- v2,a1
  · exact crossX_v2_a2 h h0 h1  -- v2,a2
  · exact crossR_v2_b0 h h0 h1  -- v2,b0
  · exact crossC_v2_b1 h h0 h1  -- v2,b1
  · exact crossC_v2_b2 h h0 h1  -- v2,b2
  · exact crossX_v2_t0 h h0 h1  -- v2,t0
  · exact crossX_v2_t1 h h0 h1  -- v2,t1
  · exact crossX_v2_t2 h h0 h1  -- v2,t2
  · exact crossX_v2_tp0 h h0 h1  -- v2,tp0
  · exact crossX_v2_tp1 h h0 h1  -- v2,tp1
  · exact crossX_v2_tp2 h h0 h1  -- v2,tp2
  · exact crossX_v2_u1 h h0 h1  -- v2,u1
  · exact crossX_v2_v1 h h0 h1  -- v2,v1
  · exact absurd rfl hcd  -- v2,u2 same block
  · exact absurd rfl hcd  -- v2,v2 same block
  · exact crossX_v2_s0 h h0 h1  -- v2,s0
  · exact crossC_v2_s21 h h0 h1  -- v2,s21
  · exact crossX_v2_ap h h0 h1  -- v2,ap
  · exact crossX_v2_am h h0 h1  -- v2,am
  · exact crossX_v2_bp h h0 h1  -- v2,bp
  · exact crossX_v2_bm h h0 h1  -- v2,bm
  · exact crossX_v2_ga h h0 h1  -- v2,ga
  · exact crossX_v2_de h h0 h1  -- v2,de
  · exact crossX_s0_a0 h h0 h1  -- s0,a0
  · exact crossC_s0_a1 h h0 h1  -- s0,a1
  · exact crossC_s0_a2 h h0 h1  -- s0,a2
  · exact crossX_s0_b0 h h0 h1  -- s0,b0
  · exact crossX_s0_b1 h h0 h1  -- s0,b1
  · exact crossX_s0_b2 h h0 h1  -- s0,b2
  · exact crossX_s0_t0 h h0 h1  -- s0,t0
  · exact crossX_s0_t1 h h0 h1  -- s0,t1
  · exact crossX_s0_t2 h h0 h1  -- s0,t2
  · exact crossX_s0_tp0 h h0 h1  -- s0,tp0
  · exact crossX_s0_tp1 h h0 h1  -- s0,tp1
  · exact crossX_s0_tp2 h h0 h1  -- s0,tp2
  · exact crossR_s0_u1 h h0 h1  -- s0,u1
  · exact crossR_s0_v1 h h0 h1  -- s0,v1
  · exact crossX_s0_u2 h h0 h1  -- s0,u2
  · exact crossX_s0_v2 h h0 h1  -- s0,v2
  · exact absurd rfl hcd  -- s0,s0 same block
  · exact crossX_s0_s21 h h0 h1  -- s0,s21
  · exact crossX_s0_ap h h0 h1  -- s0,ap
  · exact crossX_s0_am h h0 h1  -- s0,am
  · exact crossX_s0_bp h h0 h1  -- s0,bp
  · exact crossX_s0_bm h h0 h1  -- s0,bm
  · exact crossX_s0_ga h h0 h1  -- s0,ga
  · exact crossX_s0_de h h0 h1  -- s0,de
  · exact crossX_s21_a0 h h0 h1  -- s21,a0
  · exact crossX_s21_a1 h h0 h1  -- s21,a1
  · exact crossX_s21_a2 h h0 h1  -- s21,a2
  · exact crossX_s21_b0 h h0 h1  -- s21,b0
  · exact crossC_s21_b1 h h0 h1  -- s21,b1
  · exact crossC_s21_b2 h h0 h1  -- s21,b2
  · exact crossX_s21_t0 h h0 h1  -- s21,t0
  · exact crossX_s21_t1 h h0 h1  -- s21,t1
  · exact crossX_s21_t2 h h0 h1  -- s21,t2
  · exact crossX_s21_tp0 h h0 h1  -- s21,tp0
  · exact crossX_s21_tp1 h h0 h1  -- s21,tp1
  · exact crossX_s21_tp2 h h0 h1  -- s21,tp2
  · exact crossX_s21_u1 h h0 h1  -- s21,u1
  · exact crossX_s21_v1 h h0 h1  -- s21,v1
  · exact crossR_s21_u2 h h0 h1  -- s21,u2
  · exact crossC_s21_v2 h h0 h1  -- s21,v2
  · exact crossX_s21_s0 h h0 h1  -- s21,s0
  · exact absurd rfl hcd  -- s21,s21 same block
  · exact crossX_s21_ap h h0 h1  -- s21,ap
  · exact crossX_s21_am h h0 h1  -- s21,am
  · exact crossX_s21_bp h h0 h1  -- s21,bp
  · exact crossX_s21_bm h h0 h1  -- s21,bm
  · exact crossX_s21_ga h h0 h1  -- s21,ga
  · exact crossX_s21_de h h0 h1  -- s21,de
  · exact crossX_ap_a0 h h0 h1  -- ap,a0
  · exact crossX_ap_a1 h h0 h1  -- ap,a1
  · exact crossX_ap_a2 h h0 h1  -- ap,a2
  · exact crossX_ap_b0 h h0 h1  -- ap,b0
  · exact crossX_ap_b1 h h0 h1  -- ap,b1
  · exact crossX_ap_b2 h h0 h1  -- ap,b2
  · exact crossC_ap_t0 h h0 h1  -- ap,t0
  · exact crossC_ap_t1 h h0 h1  -- ap,t1
  · exact crossR_ap_t2 h h0 h1  -- ap,t2
  · exact crossX_ap_tp0 h h0 h1  -- ap,tp0
  · exact crossX_ap_tp1 h h0 h1  -- ap,tp1
  · exact crossX_ap_tp2 h h0 h1  -- ap,tp2
  · exact crossX_ap_u1 h h0 h1  -- ap,u1
  · exact crossX_ap_v1 h h0 h1  -- ap,v1
  · exact crossX_ap_u2 h h0 h1  -- ap,u2
  · exact crossX_ap_v2 h h0 h1  -- ap,v2
  · exact crossX_ap_s0 h h0 h1  -- ap,s0
  · exact crossX_ap_s21 h h0 h1  -- ap,s21
  · exact absurd rfl hcd  -- ap,ap same block
  · exact crossC_ap_am h h0 h1  -- ap,am
  · exact crossX_ap_bp h h0 h1  -- ap,bp
  · exact crossX_ap_bm h h0 h1  -- ap,bm
  · exact crossC_ap_ga h h0 h1  -- ap,ga
  · exact crossX_ap_de h h0 h1  -- ap,de
  · exact crossX_am_a0 h h0 h1  -- am,a0
  · exact crossX_am_a1 h h0 h1  -- am,a1
  · exact crossX_am_a2 h h0 h1  -- am,a2
  · exact crossX_am_b0 h h0 h1  -- am,b0
  · exact crossX_am_b1 h h0 h1  -- am,b1
  · exact crossX_am_b2 h h0 h1  -- am,b2
  · exact crossC_am_t0 h h0 h1  -- am,t0
  · exact crossR_am_t1 h h0 h1  -- am,t1
  · exact crossC_am_t2 h h0 h1  -- am,t2
  · exact crossX_am_tp0 h h0 h1  -- am,tp0
  · exact crossX_am_tp1 h h0 h1  -- am,tp1
  · exact crossX_am_tp2 h h0 h1  -- am,tp2
  · exact crossX_am_u1 h h0 h1  -- am,u1
  · exact crossX_am_v1 h h0 h1  -- am,v1
  · exact crossX_am_u2 h h0 h1  -- am,u2
  · exact crossX_am_v2 h h0 h1  -- am,v2
  · exact crossX_am_s0 h h0 h1  -- am,s0
  · exact crossX_am_s21 h h0 h1  -- am,s21
  · exact crossC_am_ap h h0 h1  -- am,ap
  · exact absurd rfl hcd  -- am,am same block
  · exact crossX_am_bp h h0 h1  -- am,bp
  · exact crossX_am_bm h h0 h1  -- am,bm
  · exact crossR_am_ga h h0 h1  -- am,ga
  · exact crossX_am_de h h0 h1  -- am,de
  · exact crossX_bp_a0 h h0 h1  -- bp,a0
  · exact crossX_bp_a1 h h0 h1  -- bp,a1
  · exact crossX_bp_a2 h h0 h1  -- bp,a2
  · exact crossX_bp_b0 h h0 h1  -- bp,b0
  · exact crossX_bp_b1 h h0 h1  -- bp,b1
  · exact crossX_bp_b2 h h0 h1  -- bp,b2
  · exact crossX_bp_t0 h h0 h1  -- bp,t0
  · exact crossX_bp_t1 h h0 h1  -- bp,t1
  · exact crossX_bp_t2 h h0 h1  -- bp,t2
  · exact crossR_bp_tp0 h h0 h1  -- bp,tp0
  · exact crossR_bp_tp1 h h0 h1  -- bp,tp1
  · exact crossC_bp_tp2 h h0 h1  -- bp,tp2
  · exact crossX_bp_u1 h h0 h1  -- bp,u1
  · exact crossX_bp_v1 h h0 h1  -- bp,v1
  · exact crossX_bp_u2 h h0 h1  -- bp,u2
  · exact crossX_bp_v2 h h0 h1  -- bp,v2
  · exact crossX_bp_s0 h h0 h1  -- bp,s0
  · exact crossX_bp_s21 h h0 h1  -- bp,s21
  · exact crossX_bp_ap h h0 h1  -- bp,ap
  · exact crossX_bp_am h h0 h1  -- bp,am
  · exact absurd rfl hcd  -- bp,bp same block
  · exact crossC_bp_bm h h0 h1  -- bp,bm
  · exact crossX_bp_ga h h0 h1  -- bp,ga
  · exact crossR_bp_de h h0 h1  -- bp,de
  · exact crossX_bm_a0 h h0 h1  -- bm,a0
  · exact crossX_bm_a1 h h0 h1  -- bm,a1
  · exact crossX_bm_a2 h h0 h1  -- bm,a2
  · exact crossX_bm_b0 h h0 h1  -- bm,b0
  · exact crossX_bm_b1 h h0 h1  -- bm,b1
  · exact crossX_bm_b2 h h0 h1  -- bm,b2
  · exact crossX_bm_t0 h h0 h1  -- bm,t0
  · exact crossX_bm_t1 h h0 h1  -- bm,t1
  · exact crossX_bm_t2 h h0 h1  -- bm,t2
  · exact crossC_bm_tp0 h h0 h1  -- bm,tp0
  · exact crossC_bm_tp1 h h0 h1  -- bm,tp1
  · exact crossR_bm_tp2 h h0 h1  -- bm,tp2
  · exact crossX_bm_u1 h h0 h1  -- bm,u1
  · exact crossX_bm_v1 h h0 h1  -- bm,v1
  · exact crossX_bm_u2 h h0 h1  -- bm,u2
  · exact crossX_bm_v2 h h0 h1  -- bm,v2
  · exact crossX_bm_s0 h h0 h1  -- bm,s0
  · exact crossX_bm_s21 h h0 h1  -- bm,s21
  · exact crossX_bm_ap h h0 h1  -- bm,ap
  · exact crossX_bm_am h h0 h1  -- bm,am
  · exact crossC_bm_bp h h0 h1  -- bm,bp
  · exact absurd rfl hcd  -- bm,bm same block
  · exact crossX_bm_ga h h0 h1  -- bm,ga
  · exact crossC_bm_de h h0 h1  -- bm,de
  · exact crossX_ga_a0 h h0 h1  -- ga,a0
  · exact crossX_ga_a1 h h0 h1  -- ga,a1
  · exact crossX_ga_a2 h h0 h1  -- ga,a2
  · exact crossX_ga_b0 h h0 h1  -- ga,b0
  · exact crossX_ga_b1 h h0 h1  -- ga,b1
  · exact crossX_ga_b2 h h0 h1  -- ga,b2
  · exact crossR_ga_t0 h h0 h1  -- ga,t0
  · exact crossC_ga_t1 h h0 h1  -- ga,t1
  · exact crossC_ga_t2 h h0 h1  -- ga,t2
  · exact crossX_ga_tp0 h h0 h1  -- ga,tp0
  · exact crossX_ga_tp1 h h0 h1  -- ga,tp1
  · exact crossX_ga_tp2 h h0 h1  -- ga,tp2
  · exact crossX_ga_u1 h h0 h1  -- ga,u1
  · exact crossX_ga_v1 h h0 h1  -- ga,v1
  · exact crossX_ga_u2 h h0 h1  -- ga,u2
  · exact crossX_ga_v2 h h0 h1  -- ga,v2
  · exact crossX_ga_s0 h h0 h1  -- ga,s0
  · exact crossX_ga_s21 h h0 h1  -- ga,s21
  · exact crossC_ga_ap h h0 h1  -- ga,ap
  · exact crossR_ga_am h h0 h1  -- ga,am
  · exact crossX_ga_bp h h0 h1  -- ga,bp
  · exact crossX_ga_bm h h0 h1  -- ga,bm
  · exact absurd rfl hcd  -- ga,ga same block
  · exact crossX_ga_de h h0 h1  -- ga,de
  · exact crossX_de_a0 h h0 h1  -- de,a0
  · exact crossX_de_a1 h h0 h1  -- de,a1
  · exact crossX_de_a2 h h0 h1  -- de,a2
  · exact crossX_de_b0 h h0 h1  -- de,b0
  · exact crossX_de_b1 h h0 h1  -- de,b1
  · exact crossX_de_b2 h h0 h1  -- de,b2
  · exact crossX_de_t0 h h0 h1  -- de,t0
  · exact crossX_de_t1 h h0 h1  -- de,t1
  · exact crossX_de_t2 h h0 h1  -- de,t2
  · exact crossR_de_tp0 h h0 h1  -- de,tp0
  · exact crossC_de_tp1 h h0 h1  -- de,tp1
  · exact crossC_de_tp2 h h0 h1  -- de,tp2
  · exact crossX_de_u1 h h0 h1  -- de,u1
  · exact crossX_de_v1 h h0 h1  -- de,v1
  · exact crossX_de_u2 h h0 h1  -- de,u2
  · exact crossX_de_v2 h h0 h1  -- de,v2
  · exact crossX_de_s0 h h0 h1  -- de,s0
  · exact crossX_de_s21 h h0 h1  -- de,s21
  · exact crossX_de_ap h h0 h1  -- de,ap
  · exact crossX_de_am h h0 h1  -- de,am
  · exact crossR_de_bp h h0 h1  -- de,bp
  · exact crossC_de_bm h h0 h1  -- de,bm
  · exact crossX_de_ga h h0 h1  -- de,ga
  · exact absurd rfl hcd  -- de,de same block

end KWCrossComplete020

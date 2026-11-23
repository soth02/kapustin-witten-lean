/-
Job `zero-quadratic-decomposition-025`, target `Z0-DEC-Q-Lean`.

`BasisBridge025`: the interface layer.  Generic bilinearity of the raw form
`B012` over Finset sums (no `h`-algebra, no curve relation), the identification
of the accepted `KWCrossComplete020.colOf` columns with the accepted
`KWBasis016.col_*` columns, the matching selector list `selOf`, and the
reconstruction of an arbitrary `z : Fin 24 -> Real` as `sum k, selOf k z * colOf k`.

Nothing here assumes symmetry of `R096`, a shift `R + 2G`, a sign or positivity.
-/
import CrossComplete020
import Recon016
import RestrictionsConsumer024

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWBasisBridge025

open KWZeroRaw012 KWPhysK2096 KWBasis016 KWCrossComplete020

/-! ## 1.  Generic bilinearity of `B012` (no curve algebra) -/

theorem B012_contract (h : ℝ) (c d : Fin 24 → ℝ) :
    B012 h c d = ∑ i : Fin 24, c i * (∑ j : Fin 24, R096 h i j * d j) := by
  unfold B012
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem B012_contract_right (h : ℝ) (c d : Fin 24 → ℝ) :
    B012 h c d = ∑ j : Fin 24, (∑ i : Fin 24, c i * R096 h i j) * d j := by
  unfold B012
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_mul]

theorem B012_sum_left (h : ℝ) (f : Fin 24 → Fin 24 → ℝ) (d : Fin 24 → ℝ) :
    B012 h (fun i => ∑ k : Fin 24, f k i) d = ∑ k : Fin 24, B012 h (f k) d := by
  simp only [B012_contract, Finset.sum_mul]
  exact Finset.sum_comm

theorem B012_sum_right (h : ℝ) (c : Fin 24 → ℝ) (g : Fin 24 → Fin 24 → ℝ) :
    B012 h c (fun j => ∑ l : Fin 24, g l j) = ∑ l : Fin 24, B012 h c (g l) := by
  simp only [B012_contract_right, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Raw bilinear expansion.**  A `B012` pairing of two Finset-indexed linear
combinations is the double sum of the column pairings. -/
theorem B012_bilin (h : ℝ) (f g : Fin 24 → Fin 24 → ℝ) :
    B012 h (fun i => ∑ k : Fin 24, f k i) (fun j => ∑ l : Fin 24, g l j)
      = ∑ k : Fin 24, ∑ l : Fin 24, B012 h (f k) (g l) := by
  rw [B012_sum_left]
  exact Finset.sum_congr rfl (fun k _ => B012_sum_right h (f k) g)

theorem B012_smul_left (h : ℝ) (r : ℝ) (c d : Fin 24 → ℝ) :
    B012 h (fun i => r * c i) d = r * B012 h c d := by
  unfold B012
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem B012_smul_right (h : ℝ) (r : ℝ) (c d : Fin 24 → ℝ) :
    B012 h c (fun j => r * d j) = r * B012 h c d := by
  unfold B012
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-! ## 2.  The 24 selectors, in the accepted `colOf` order -/

/-- Selector `k` reads off the coefficient of the accepted column `colOf k`.
The order is exactly `KWCrossComplete020.colOf`, i.e. the order of
`KWBasis016.recon`. -/
noncomputable def selOf (k : Fin 24) (z : Fin 24 → ℝ) : ℝ :=
  match (k : ℕ) with
  | 0 => sel_a0 z  | 1 => sel_a1 z  | 2 => sel_a2 z
  | 3 => sel_b0 z  | 4 => sel_b1 z  | 5 => sel_b2 z
  | 6 => sel_t0 z  | 7 => sel_t1 z  | 8 => sel_t2 z
  | 9 => sel_tp0 z | 10 => sel_tp1 z | 11 => sel_tp2 z
  | 12 => sel_u1 z | 13 => sel_v1 z | 14 => sel_u2 z | 15 => sel_v2 z
  | 16 => sel_s0 z | 17 => sel_s21 z
  | 18 => sel_ap z | 19 => sel_am z | 20 => sel_bp z | 21 => sel_bm z
  | 22 => sel_ga z | 23 => sel_de z
  | _ => 0

/-! ## 3.  (column alias lemmas: see attempts/BasisBridge025.attempt2-FAILED.lean) -/

/-! ## 4.  (Finset-form reconstruction: see attempts/, NOT delivered) -/

/-! ## 5.  Additivity (used by the two-block discriminator) -/

theorem B012_add_left (h : ℝ) (c c' d : Fin 24 → ℝ) :
    B012 h (fun i => c i + c' i) d = B012 h c d + B012 h c' d := by
  unfold B012
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem B012_add_right (h : ℝ) (c d d' : Fin 24 → ℝ) :
    B012 h c (fun j => d j + d' j) = B012 h c d + B012 h c d' := by
  unfold B012
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-! ## 6.  FIRST DISCRIMINATOR (frozen plan, minute 12)

A raw two-block identity on the ACTUAL mixed vector `colOf 0 + colOf 16`
(the `FI-A` column `e18` and the `E0` scalar column `e0`, blocks 0 and 6),
and a doubled-column instance built on `colOf 1 = e4 + e8`.  Both are proved
ONLY from the accepted complete cross interface `cross_complete020` and generic
bilinearity: no symmetry, no shift, no restriction value, no positivity. -/

/-- Mixed two-block baseline, at arbitrary coefficients. -/
theorem two_block_mixed025 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (x y : ℝ) :
    Q012 h (fun i => x * colOf 0 i + y * colOf 16 i)
      = (x * x) * B012 h (colOf 0) (colOf 0)
        + (y * y) * B012 h (colOf 16) (colOf 16) := by
  have hc : B012 h (colOf 0) (colOf 16) = 0 :=
    cross_complete020 h h0 h1 0 16 (by decide)
  have hc' : B012 h (colOf 16) (colOf 0) = 0 :=
    cross_complete020 h h0 h1 16 0 (by decide)
  unfold Q012
  rw [B012_add_left, B012_add_right, B012_add_right,
    B012_smul_left, B012_smul_left, B012_smul_left, B012_smul_left,
    B012_smul_right, B012_smul_right, B012_smul_right, B012_smul_right,
    hc, hc']
  ring

/-- Doubled-column instance: `colOf 1 = e4 + e8` carries Euclidean weight 2 but
is a SINGLE raw column, so its mixed pairing against another block still
vanishes in both orders. -/
theorem doubled_column025 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (x y : ℝ) :
    Q012 h (fun i => x * colOf 1 i + y * colOf 16 i)
      = (x * x) * B012 h (colOf 1) (colOf 1)
        + (y * y) * B012 h (colOf 16) (colOf 16) := by
  have hc : B012 h (colOf 1) (colOf 16) = 0 :=
    cross_complete020 h h0 h1 1 16 (by decide)
  have hc' : B012 h (colOf 16) (colOf 1) = 0 :=
    cross_complete020 h h0 h1 16 1 (by decide)
  unfold Q012
  rw [B012_add_left, B012_add_right, B012_add_right,
    B012_smul_left, B012_smul_left, B012_smul_left, B012_smul_left,
    B012_smul_right, B012_smul_right, B012_smul_right, B012_smul_right,
    hc, hc']
  ring

end KWBasisBridge025

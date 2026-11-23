/-
Packet 057 -- EXPLICIT ROW EQUATIONS (generated, then machine-checked).

Every lemma below is a single `match` branch of a PINNED accepted055 action,
stated at a LITERAL index on an OPAQUE argument and closed by `rfl`.  The two
sum-expansion lemmas put `∑ i : Fin n, f i` into numeral-indexed terms on an
opaque `f`, so the row equations apply as ordinary rewrite rules and no
48-branch match is ever unfolded under a `Fin.succ` chain (the measured 056
bottleneck: 159 s of simp match-unfolding).

Source of every coefficient: work/auto-kw-angular-review-055/src/ModeOneData055.lean
SHA256 5422979eb762d2e70c5f3ec054b194b052f79fc639a10f6bbdd3adb213b5c466, parsed and re-serialised byte-identically by
computation/generate_rows057.py.  Generated text is not evidence; the pinned
Lean binary checking these `rfl`s is.
-/
import BlockInterface056

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWDensity057

open KWDensity055 KWDensity056

/-! ### Sum expansion at numeral indices (opaque `f`) -/

theorem sum_univ_24_057 (f : Fin 24 → ℝ) : ∑ i : Fin 24, f i =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  simp [Fin.sum_univ_succ]
  ring

theorem sum_univ_48_057 (f : Fin 48 → ℝ) : ∑ i : Fin 48, f i =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 := by
  simp [Fin.sum_univ_succ]
  ring

/-! ### Rows of the four `Fin 24` actions (opaque `x`) -/

theorem a_row057_0 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 0 = (-(h * s)) * x 3 + (((1 : ℝ) + -(h ^ 2))) * x 9 := rfl
theorem a_row057_1 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 1 = (-(h * s)) * x 4 + (((1 : ℝ) + -(h ^ 2))) * x 10 := rfl
theorem a_row057_2 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 2 = (-(h * s)) * x 5 + (((1 : ℝ) + -(h ^ 2))) * x 11 := rfl
theorem a_row057_3 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 3 = (h * s) * x 0 + (((-1 : ℝ) + h ^ 2)) * x 18 := rfl
theorem a_row057_4 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 4 = (h * s) * x 1 + (((-1 : ℝ) + h ^ 2)) * x 19 := rfl
theorem a_row057_5 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 5 = (h * s) * x 2 + (((-1 : ℝ) + h ^ 2)) * x 20 := rfl
theorem a_row057_6 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 6 = (((1 : ℝ) + -(h ^ 2))) * x 15 + (h * s) * x 21 := rfl
theorem a_row057_7 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 7 = (((1 : ℝ) + -(h ^ 2))) * x 16 + (h * s) * x 22 := rfl
theorem a_row057_8 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 8 = (((1 : ℝ) + -(h ^ 2))) * x 17 + (h * s) * x 23 := rfl
theorem a_row057_9 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 9 = (((-1 : ℝ) + h ^ 2)) * x 0 + (-(h * s)) * x 18 := rfl
theorem a_row057_10 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 10 = (((-1 : ℝ) + h ^ 2)) * x 1 + (-(h * s)) * x 19 := rfl
theorem a_row057_11 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 11 = (((-1 : ℝ) + h ^ 2)) * x 2 + (-(h * s)) * x 20 := rfl
theorem a_row057_12 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 12 = (-(h * s)) * x 15 + (((1 : ℝ) + -(h ^ 2))) * x 21 := rfl
theorem a_row057_13 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 13 = (-(h * s)) * x 16 + (((1 : ℝ) + -(h ^ 2))) * x 22 := rfl
theorem a_row057_14 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 14 = (-(h * s)) * x 17 + (((1 : ℝ) + -(h ^ 2))) * x 23 := rfl
theorem a_row057_15 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 15 = (((-1 : ℝ) + h ^ 2)) * x 6 + (h * s) * x 12 := rfl
theorem a_row057_16 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 16 = (((-1 : ℝ) + h ^ 2)) * x 7 + (h * s) * x 13 := rfl
theorem a_row057_17 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 17 = (((-1 : ℝ) + h ^ 2)) * x 8 + (h * s) * x 14 := rfl
theorem a_row057_18 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 18 = (((1 : ℝ) + -(h ^ 2))) * x 3 + (h * s) * x 9 := rfl
theorem a_row057_19 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 19 = (((1 : ℝ) + -(h ^ 2))) * x 4 + (h * s) * x 10 := rfl
theorem a_row057_20 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 20 = (((1 : ℝ) + -(h ^ 2))) * x 5 + (h * s) * x 11 := rfl
theorem a_row057_21 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 21 = (-(h * s)) * x 6 + (((-1 : ℝ) + h ^ 2)) * x 12 := rfl
theorem a_row057_22 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 22 = (-(h * s)) * x 7 + (((-1 : ℝ) + h ^ 2)) * x 13 := rfl
theorem a_row057_23 (h s : ℝ) (x : Fin 24 → ℝ) :
    A055 h s x 23 = (-(h * s)) * x 8 + (((-1 : ℝ) + h ^ 2)) * x 14 := rfl
theorem d_row057_0 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 0 = (s / (h)) * x 17 + (-(s) / (h)) * x 19 := rfl
theorem d_row057_1 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 1 = (s) * x 8 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 14 + (s / (h)) * x 18 := rfl
theorem d_row057_2 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 2 = (-(s)) * x 7 + (((1 : ℝ) + h ^ 2) / (h)) * x 13 + (-(s) / (h)) * x 15 := rfl
theorem d_row057_3 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 3 = ((-1 : ℝ) / (s)) * x 0 + (-(s) / (h)) * x 10 + (s / (h)) * x 14 := rfl
theorem d_row057_4 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 4 = ((-1 : ℝ) / (s)) * x 1 + (s / (h)) * x 9 + (((1 : ℝ) + h ^ 2) / (h)) * x 17 + (s) * x 23 := rfl
theorem d_row057_5 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 5 = ((-1 : ℝ) / (s)) * x 2 + (-(s) / (h)) * x 12 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 16 + (-(s)) * x 22 := rfl
theorem d_row057_6 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 6 = (-(s) / (h)) * x 11 + (-(s) / (h)) * x 13 + ((-1 : ℝ) / (s)) * x 21 := rfl
theorem d_row057_7 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 7 = (-(s)) * x 2 + (s / (h)) * x 12 + (((1 : ℝ) + h ^ 2) / (h)) * x 20 + ((-1 : ℝ) / (s)) * x 22 := rfl
theorem d_row057_8 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 8 = (s) * x 1 + (s / (h)) * x 9 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 19 + ((-1 : ℝ) / (s)) * x 23 := rfl
theorem d_row057_9 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 9 = (s / (h)) * x 4 + (s / (h)) * x 8 := rfl
theorem d_row057_10 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 10 = (-(s) / (h)) * x 3 + (-(s)) * x 17 + (((1 : ℝ) + h ^ 2) / (h)) * x 23 := rfl
theorem d_row057_11 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 11 = (-(s) / (h)) * x 6 + (s) * x 16 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 22 := rfl
theorem d_row057_12 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 12 = (-(s) / (h)) * x 5 + (s / (h)) * x 7 := rfl
theorem d_row057_13 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 13 = (((1 : ℝ) + h ^ 2) / (h)) * x 2 + (-(s) / (h)) * x 6 + (s) * x 20 := rfl
theorem d_row057_14 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 14 = (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 1 + (s / (h)) * x 3 + (-(s)) * x 19 := rfl
theorem d_row057_15 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 15 = (-(s) / (h)) * x 2 + ((-1 : ℝ) / (s)) * x 12 + (s / (h)) * x 22 := rfl
theorem d_row057_16 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 16 = (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 5 + (s) * x 11 + ((-1 : ℝ) / (s)) * x 13 + (-(s) / (h)) * x 21 := rfl
theorem d_row057_17 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 17 = (s / (h)) * x 0 + (((1 : ℝ) + h ^ 2) / (h)) * x 4 + (-(s)) * x 10 + ((-1 : ℝ) / (s)) * x 14 := rfl
theorem d_row057_18 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 18 = (s / (h)) * x 1 + ((-1 : ℝ) / (s)) * x 9 + (s / (h)) * x 23 := rfl
theorem d_row057_19 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 19 = (-(s) / (h)) * x 0 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 8 + ((-1 : ℝ) / (s)) * x 10 + (-(s)) * x 14 := rfl
theorem d_row057_20 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 20 = (((1 : ℝ) + h ^ 2) / (h)) * x 7 + ((-1 : ℝ) / (s)) * x 11 + (s) * x 13 + (-(s) / (h)) * x 21 := rfl
theorem d_row057_21 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 21 = (-(s) / (h)) * x 16 + (-(s) / (h)) * x 20 := rfl
theorem d_row057_22 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 22 = (-(s)) * x 5 + (((-1 : ℝ) + -(h ^ 2)) / (h)) * x 11 + (s / (h)) * x 15 := rfl
theorem d_row057_23 (h s : ℝ) (x : Fin 24 → ℝ) :
    D055 h s x 23 = (s) * x 4 + (((1 : ℝ) + h ^ 2) / (h)) * x 10 + (s / (h)) * x 18 := rfl
theorem cphi_row057_0 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 0 = ((1 : ℝ) / (s)) * x 6 := rfl
theorem cphi_row057_1 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 1 = ((1 : ℝ) / (s)) * x 7 := rfl
theorem cphi_row057_2 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 2 = ((1 : ℝ) / (s)) * x 8 := rfl
theorem cphi_row057_3 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 3 = ((1 : ℝ) / (s)) * x 21 := rfl
theorem cphi_row057_4 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 4 = ((1 : ℝ) / (s)) * x 22 := rfl
theorem cphi_row057_5 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 5 = ((1 : ℝ) / (s)) * x 23 := rfl
theorem cphi_row057_6 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 6 = ((-1 : ℝ) / (s)) * x 0 := rfl
theorem cphi_row057_7 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 7 = ((-1 : ℝ) / (s)) * x 1 := rfl
theorem cphi_row057_8 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 8 = ((-1 : ℝ) / (s)) * x 2 := rfl
theorem cphi_row057_9 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 9 = ((-1 : ℝ) / (s)) * x 15 := rfl
theorem cphi_row057_10 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 10 = ((-1 : ℝ) / (s)) * x 16 := rfl
theorem cphi_row057_11 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 11 = ((-1 : ℝ) / (s)) * x 17 := rfl
theorem cphi_row057_12 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 12 = ((1 : ℝ) / (s)) * x 18 := rfl
theorem cphi_row057_13 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 13 = ((1 : ℝ) / (s)) * x 19 := rfl
theorem cphi_row057_14 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 14 = ((1 : ℝ) / (s)) * x 20 := rfl
theorem cphi_row057_15 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 15 = ((1 : ℝ) / (s)) * x 9 := rfl
theorem cphi_row057_16 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 16 = ((1 : ℝ) / (s)) * x 10 := rfl
theorem cphi_row057_17 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 17 = ((1 : ℝ) / (s)) * x 11 := rfl
theorem cphi_row057_18 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 18 = ((-1 : ℝ) / (s)) * x 12 := rfl
theorem cphi_row057_19 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 19 = ((-1 : ℝ) / (s)) * x 13 := rfl
theorem cphi_row057_20 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 20 = ((-1 : ℝ) / (s)) * x 14 := rfl
theorem cphi_row057_21 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 21 = ((-1 : ℝ) / (s)) * x 3 := rfl
theorem cphi_row057_22 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 22 = ((-1 : ℝ) / (s)) * x 4 := rfl
theorem cphi_row057_23 (h s : ℝ) (x : Fin 24 → ℝ) :
    Cphi055 h s x 23 = ((-1 : ℝ) / (s)) * x 5 := rfl
theorem gamma_row057_0 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 0 = (s) * x 3 + (h) * x 9 := rfl
theorem gamma_row057_1 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 1 = (s) * x 4 + (h) * x 10 := rfl
theorem gamma_row057_2 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 2 = (s) * x 5 + (h) * x 11 := rfl
theorem gamma_row057_3 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 3 = (-(s)) * x 0 + (-(h)) * x 18 := rfl
theorem gamma_row057_4 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 4 = (-(s)) * x 1 + (-(h)) * x 19 := rfl
theorem gamma_row057_5 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 5 = (-(s)) * x 2 + (-(h)) * x 20 := rfl
theorem gamma_row057_6 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 6 = (h) * x 15 + (-(s)) * x 21 := rfl
theorem gamma_row057_7 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 7 = (h) * x 16 + (-(s)) * x 22 := rfl
theorem gamma_row057_8 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 8 = (h) * x 17 + (-(s)) * x 23 := rfl
theorem gamma_row057_9 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 9 = (-(h)) * x 0 + (s) * x 18 := rfl
theorem gamma_row057_10 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 10 = (-(h)) * x 1 + (s) * x 19 := rfl
theorem gamma_row057_11 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 11 = (-(h)) * x 2 + (s) * x 20 := rfl
theorem gamma_row057_12 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 12 = (s) * x 15 + (h) * x 21 := rfl
theorem gamma_row057_13 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 13 = (s) * x 16 + (h) * x 22 := rfl
theorem gamma_row057_14 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 14 = (s) * x 17 + (h) * x 23 := rfl
theorem gamma_row057_15 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 15 = (-(h)) * x 6 + (-(s)) * x 12 := rfl
theorem gamma_row057_16 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 16 = (-(h)) * x 7 + (-(s)) * x 13 := rfl
theorem gamma_row057_17 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 17 = (-(h)) * x 8 + (-(s)) * x 14 := rfl
theorem gamma_row057_18 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 18 = (h) * x 3 + (-(s)) * x 9 := rfl
theorem gamma_row057_19 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 19 = (h) * x 4 + (-(s)) * x 10 := rfl
theorem gamma_row057_20 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 20 = (h) * x 5 + (-(s)) * x 11 := rfl
theorem gamma_row057_21 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 21 = (s) * x 6 + (-(h)) * x 12 := rfl
theorem gamma_row057_22 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 22 = (s) * x 7 + (-(h)) * x 13 := rfl
theorem gamma_row057_23 (h s : ℝ) (x : Fin 24 → ℝ) :
    Gamma055 h s x 23 = (s) * x 8 + (-(h)) * x 14 := rfl

/-! ### Rows of the three `Fin 48` actions (opaque `x`) -/

theorem v1_row057_0 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 0 = (((2 : ℝ) + (-2 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 0 + ((2 : ℝ) / (s ^ 2)) * x 45 := rfl
theorem v1_row057_1 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 1 = (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 1 + ((-2 : ℝ)) * x 23 + ((2 : ℝ)) * x 26 + ((2 : ℝ) / (s ^ 2)) * x 46 := rfl
theorem v1_row057_2 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 2 = (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 2 + ((2 : ℝ)) * x 22 + ((-2 : ℝ)) * x 25 + ((2 : ℝ) / (s ^ 2)) * x 47 := rfl
theorem v1_row057_3 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 3 = (((2 : ℝ) + (-3 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 3 + ((-2 : ℝ) * h) * x 17 + ((2 : ℝ) * h) * x 19 := rfl
theorem v1_row057_4 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 4 = (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 4 + ((-4 : ℝ) * h ^ 2) * x 8 + (((-4 : ℝ) * h + (4 : ℝ) * h ^ 3) / (s)) * x 14 + ((-2 : ℝ) * h) * x 18 + ((2 : ℝ)) * x 29 := rfl
theorem v1_row057_5 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 5 = (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 5 + ((4 : ℝ) * h ^ 2) * x 7 + (((4 : ℝ) * h + (-4 : ℝ) * h ^ 3) / (s)) * x 13 + ((2 : ℝ) * h) * x 15 + ((-2 : ℝ)) * x 28 := rfl
theorem v1_row057_6 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 6 = (((2 : ℝ) + (-3 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 6 + ((2 : ℝ) * h) * x 16 + ((2 : ℝ) * h) * x 20 := rfl
theorem v1_row057_7 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 7 = ((4 : ℝ) * h ^ 2) * x 5 + (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 7 + (((-4 : ℝ) * h + (4 : ℝ) * h ^ 3) / (s)) * x 11 + ((-2 : ℝ) * h) * x 15 + ((2 : ℝ)) * x 32 := rfl
theorem v1_row057_8 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 8 = ((-4 : ℝ) * h ^ 2) * x 4 + (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 8 + (((4 : ℝ) * h + (-4 : ℝ) * h ^ 3) / (s)) * x 10 + ((-2 : ℝ) * h) * x 18 + ((-2 : ℝ)) * x 31 := rfl
theorem v1_row057_9 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 9 = (((2 : ℝ) + (-2 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 9 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 17 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 19 + ((-2 : ℝ) / (s ^ 2)) * x 36 := rfl
theorem v1_row057_10 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 10 = (((4 : ℝ) * h + (-4 : ℝ) * h ^ 3) / (s)) * x 8 + (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 10 + (((-2 : ℝ) + (4 : ℝ) * h ^ 2 + (-4 : ℝ) * h ^ 4) / (h ^ 2)) * x 14 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 18 + ((2 : ℝ)) * x 35 + ((-2 : ℝ) / (s ^ 2)) * x 37 := rfl
theorem v1_row057_11 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 11 = (((-4 : ℝ) * h + (4 : ℝ) * h ^ 3) / (s)) * x 7 + (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 11 + (((2 : ℝ) + (-4 : ℝ) * h ^ 2 + (4 : ℝ) * h ^ 4) / (h ^ 2)) * x 13 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 15 + ((-2 : ℝ)) * x 34 + ((-2 : ℝ) / (s ^ 2)) * x 38 := rfl
theorem v1_row057_12 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 12 = (((2 : ℝ) + (-2 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 12 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 16 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 20 + ((2 : ℝ) / (s ^ 2)) * x 33 := rfl
theorem v1_row057_13 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 13 = (((4 : ℝ) * h + (-4 : ℝ) * h ^ 3) / (s)) * x 5 + (((2 : ℝ) + (-4 : ℝ) * h ^ 2 + (4 : ℝ) * h ^ 4) / (h ^ 2)) * x 11 + (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 13 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 15 + ((2 : ℝ) / (s ^ 2)) * x 34 + ((2 : ℝ)) * x 38 := rfl
theorem v1_row057_14 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 14 = (((-4 : ℝ) * h + (4 : ℝ) * h ^ 3) / (s)) * x 4 + (((-2 : ℝ) + (4 : ℝ) * h ^ 2 + (-4 : ℝ) * h ^ 4) / (h ^ 2)) * x 10 + (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 14 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 18 + ((2 : ℝ) / (s ^ 2)) * x 35 + ((-2 : ℝ)) * x 37 := rfl
theorem v1_row057_15 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 15 = ((2 : ℝ) * h) * x 5 + ((-2 : ℝ) * h) * x 7 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 11 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 13 + (((2 : ℝ) + (-3 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 15 := rfl
theorem v1_row057_16 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 16 = ((2 : ℝ) * h) * x 6 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 12 + (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 16 + (((2 : ℝ) + (-2 : ℝ) * h ^ 2) / (h ^ 2)) * x 20 + ((2 : ℝ)) * x 41 := rfl
theorem v1_row057_17 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 17 = ((-2 : ℝ) * h) * x 3 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 9 + (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 17 + (((-2 : ℝ) + (2 : ℝ) * h ^ 2) / (h ^ 2)) * x 19 + ((-2 : ℝ)) * x 40 := rfl
theorem v1_row057_18 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 18 = ((-2 : ℝ) * h) * x 4 + ((-2 : ℝ) * h) * x 8 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 10 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 14 + (((2 : ℝ) + (-3 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 18 := rfl
theorem v1_row057_19 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 19 = ((2 : ℝ) * h) * x 3 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 9 + (((-2 : ℝ) + (2 : ℝ) * h ^ 2) / (h ^ 2)) * x 17 + (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 19 + ((2 : ℝ)) * x 44 := rfl
theorem v1_row057_20 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 20 = ((2 : ℝ) * h) * x 6 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 12 + (((2 : ℝ) + (-2 : ℝ) * h ^ 2) / (h ^ 2)) * x 16 + (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 20 + ((-2 : ℝ)) * x 43 := rfl
theorem v1_row057_21 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 21 = (((2 : ℝ) + (-2 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 21 + ((-2 : ℝ) / (s ^ 2)) * x 24 := rfl
theorem v1_row057_22 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 22 = ((2 : ℝ)) * x 2 + (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 22 + ((-2 : ℝ) / (s ^ 2)) * x 25 + ((2 : ℝ)) * x 47 := rfl
theorem v1_row057_23 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 23 = ((-2 : ℝ)) * x 1 + (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 23 + ((-2 : ℝ) / (s ^ 2)) * x 26 + ((-2 : ℝ)) * x 46 := rfl
theorem v1_row057_24 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 24 = ((-2 : ℝ) / (s ^ 2)) * x 21 + (((2 : ℝ) + (-2 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 24 := rfl
theorem v1_row057_25 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 25 = ((-2 : ℝ)) * x 2 + ((-2 : ℝ) / (s ^ 2)) * x 22 + (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 25 + ((-2 : ℝ)) * x 47 := rfl
theorem v1_row057_26 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 26 = ((2 : ℝ)) * x 1 + ((-2 : ℝ) / (s ^ 2)) * x 23 + (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 26 + ((2 : ℝ)) * x 46 := rfl
theorem v1_row057_27 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 27 = (((2 : ℝ) + (-3 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 27 + ((-2 : ℝ) * h) * x 41 + ((2 : ℝ) * h) * x 43 := rfl
theorem v1_row057_28 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 28 = ((-2 : ℝ)) * x 5 + (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 28 + ((-4 : ℝ) * h ^ 2) * x 32 + (((-4 : ℝ) * h + (4 : ℝ) * h ^ 3) / (s)) * x 38 + ((-2 : ℝ) * h) * x 42 := rfl
theorem v1_row057_29 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 29 = ((2 : ℝ)) * x 4 + (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 29 + ((4 : ℝ) * h ^ 2) * x 31 + (((4 : ℝ) * h + (-4 : ℝ) * h ^ 3) / (s)) * x 37 + ((2 : ℝ) * h) * x 39 := rfl
theorem v1_row057_30 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 30 = (((2 : ℝ) + (-3 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 30 + ((2 : ℝ) * h) * x 40 + ((2 : ℝ) * h) * x 44 := rfl
theorem v1_row057_31 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 31 = ((-2 : ℝ)) * x 8 + ((4 : ℝ) * h ^ 2) * x 29 + (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 31 + (((-4 : ℝ) * h + (4 : ℝ) * h ^ 3) / (s)) * x 35 + ((-2 : ℝ) * h) * x 39 := rfl
theorem v1_row057_32 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 32 = ((2 : ℝ)) * x 7 + ((-4 : ℝ) * h ^ 2) * x 28 + (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 32 + (((4 : ℝ) * h + (-4 : ℝ) * h ^ 3) / (s)) * x 34 + ((-2 : ℝ) * h) * x 42 := rfl
theorem v1_row057_33 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 33 = ((2 : ℝ) / (s ^ 2)) * x 12 + (((2 : ℝ) + (-2 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 33 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 41 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 43 := rfl
theorem v1_row057_34 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 34 = ((-2 : ℝ)) * x 11 + ((2 : ℝ) / (s ^ 2)) * x 13 + (((4 : ℝ) * h + (-4 : ℝ) * h ^ 3) / (s)) * x 32 + (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 34 + (((-2 : ℝ) + (4 : ℝ) * h ^ 2 + (-4 : ℝ) * h ^ 4) / (h ^ 2)) * x 38 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 42 := rfl
theorem v1_row057_35 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 35 = ((2 : ℝ)) * x 10 + ((2 : ℝ) / (s ^ 2)) * x 14 + (((-4 : ℝ) * h + (4 : ℝ) * h ^ 3) / (s)) * x 31 + (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 35 + (((2 : ℝ) + (-4 : ℝ) * h ^ 2 + (4 : ℝ) * h ^ 4) / (h ^ 2)) * x 37 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 39 := rfl
theorem v1_row057_36 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 36 = ((-2 : ℝ) / (s ^ 2)) * x 9 + (((2 : ℝ) + (-2 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 36 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 40 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 44 := rfl
theorem v1_row057_37 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 37 = ((-2 : ℝ) / (s ^ 2)) * x 10 + ((-2 : ℝ)) * x 14 + (((4 : ℝ) * h + (-4 : ℝ) * h ^ 3) / (s)) * x 29 + (((2 : ℝ) + (-4 : ℝ) * h ^ 2 + (4 : ℝ) * h ^ 4) / (h ^ 2)) * x 35 + (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 37 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 39 := rfl
theorem v1_row057_38 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 38 = ((-2 : ℝ) / (s ^ 2)) * x 11 + ((2 : ℝ)) * x 13 + (((-4 : ℝ) * h + (4 : ℝ) * h ^ 3) / (s)) * x 28 + (((-2 : ℝ) + (4 : ℝ) * h ^ 2 + (-4 : ℝ) * h ^ 4) / (h ^ 2)) * x 34 + (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 38 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 42 := rfl
theorem v1_row057_39 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 39 = ((2 : ℝ) * h) * x 29 + ((-2 : ℝ) * h) * x 31 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 35 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 37 + (((2 : ℝ) + (-3 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 39 := rfl
theorem v1_row057_40 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 40 = ((-2 : ℝ)) * x 17 + ((2 : ℝ) * h) * x 30 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 36 + (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 40 + (((2 : ℝ) + (-2 : ℝ) * h ^ 2) / (h ^ 2)) * x 44 := rfl
theorem v1_row057_41 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 41 = ((2 : ℝ)) * x 16 + ((-2 : ℝ) * h) * x 27 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 33 + (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 41 + (((-2 : ℝ) + (2 : ℝ) * h ^ 2) / (h ^ 2)) * x 43 := rfl
theorem v1_row057_42 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 42 = ((-2 : ℝ) * h) * x 28 + ((-2 : ℝ) * h) * x 32 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 34 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 38 + (((2 : ℝ) + (-3 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 42 := rfl
theorem v1_row057_43 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 43 = ((-2 : ℝ)) * x 20 + ((2 : ℝ) * h) * x 27 + (((-2 : ℝ) * s + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 33 + (((-2 : ℝ) + (2 : ℝ) * h ^ 2) / (h ^ 2)) * x 41 + (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 43 := rfl
theorem v1_row057_44 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 44 = ((2 : ℝ)) * x 19 + ((2 : ℝ) * h) * x 30 + (((2 : ℝ) * s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 36 + (((2 : ℝ) + (-2 : ℝ) * h ^ 2) / (h ^ 2)) * x 40 + (((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 44 := rfl
theorem v1_row057_45 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 45 = ((2 : ℝ) / (s ^ 2)) * x 0 + (((2 : ℝ) + (-2 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 45 := rfl
theorem v1_row057_46 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 46 = ((2 : ℝ) / (s ^ 2)) * x 1 + ((-2 : ℝ)) * x 23 + ((2 : ℝ)) * x 26 + (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 46 := rfl
theorem v1_row057_47 (h s : ℝ) (x : Fin 48 → ℝ) :
    V1055 h s x 47 = ((2 : ℝ) / (s ^ 2)) * x 2 + ((2 : ℝ)) * x 22 + ((-2 : ℝ)) * x 25 + (((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 4) / (h ^ 2 * s ^ 2)) * x 47 := rfl
theorem t1_row057_0 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 0 = (-(h)) * x 0 + ((-(s) + h ^ 2 * s) / (h)) * x 4 + ((-(s) + h ^ 2 * s) / (h)) * x 8 + (((-1 : ℝ) + h ^ 2)) * x 10 + (((1 : ℝ) + -(h ^ 2))) * x 14 + ((1 / 2 : ℝ) * s) * x 18 + (-(s)) * x 39 + (-(h)) * x 45 := rfl
theorem t1_row057_1 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 1 = (-(h)) * x 1 + ((s + -(h ^ 2 * s)) / (h)) * x 3 + (((1 : ℝ) + -(h ^ 2))) * x 9 + ((2 : ℝ) * s) * x 17 + ((1 / 2 : ℝ) * s) * x 19 + (((-1 : ℝ) + h ^ 2) / (h)) * x 23 + (-(s)) * x 40 + (-(h)) * x 46 := rfl
theorem t1_row057_2 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 2 = (-(h)) * x 2 + ((s + -(h ^ 2 * s)) / (h)) * x 6 + (((-1 : ℝ) + h ^ 2)) * x 12 + ((-2 : ℝ) * s) * x 16 + ((1 / 2 : ℝ) * s) * x 20 + (((1 : ℝ) + -(h ^ 2)) / (h)) * x 22 + (-(s)) * x 41 + (-(h)) * x 47 := rfl
theorem t1_row057_3 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 3 = ((s + -(h ^ 2 * s)) / (h)) * x 1 + ((-1 / 2 : ℝ) * s) * x 9 + (((-1 : ℝ) + h ^ 2)) * x 17 + (((1 : ℝ) + -(h ^ 2))) * x 19 + ((s + -(h ^ 2 * s)) / (h)) * x 23 + (h) * x 30 + (s) * x 36 := rfl
theorem t1_row057_4 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 4 = ((-(s) + h ^ 2 * s) / (h)) * x 0 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 8 + ((-1 / 2 : ℝ) * s) * x 10 + ((2 : ℝ) * h ^ 2 * s) * x 14 + (((-1 : ℝ) + h ^ 2)) * x 18 + (h) * x 31 + (s) * x 37 := rfl
theorem t1_row057_5 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 5 = (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 7 + ((-1 / 2 : ℝ) * s) * x 11 + ((-2 : ℝ) * h ^ 2 * s) * x 13 + (((1 : ℝ) + -(h ^ 2))) * x 15 + ((-(s) + h ^ 2 * s) / (h)) * x 21 + (h) * x 32 + (s) * x 38 := rfl
theorem t1_row057_6 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 6 = ((s + -(h ^ 2 * s)) / (h)) * x 2 + ((1 / 2 : ℝ) * s) * x 12 + (((1 : ℝ) + -(h ^ 2))) * x 16 + (((1 : ℝ) + -(h ^ 2))) * x 20 + ((-(s) + h ^ 2 * s) / (h)) * x 22 + (-(h)) * x 27 + (s) * x 33 := rfl
theorem t1_row057_7 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 7 = (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 5 + ((2 : ℝ) * h ^ 2 * s) * x 11 + ((1 / 2 : ℝ) * s) * x 13 + (((-1 : ℝ) + h ^ 2)) * x 15 + ((s + -(h ^ 2 * s)) / (h)) * x 21 + (-(h)) * x 28 + (s) * x 34 := rfl
theorem t1_row057_8 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 8 = ((-(s) + h ^ 2 * s) / (h)) * x 0 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 4 + ((-2 : ℝ) * h ^ 2 * s) * x 10 + ((1 / 2 : ℝ) * s) * x 14 + (((-1 : ℝ) + h ^ 2)) * x 18 + (-(h)) * x 29 + (s) * x 35 := rfl
theorem t1_row057_9 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 9 = (((1 : ℝ) + -(h ^ 2))) * x 1 + ((-1 / 2 : ℝ) * s) * x 3 + (-(h)) * x 9 + ((s + -(h ^ 2 * s)) / (h)) * x 17 + ((-(s) + h ^ 2 * s) / (h)) * x 19 + (((1 : ℝ) + -(h ^ 2))) * x 23 + (-(s)) * x 30 + (h) * x 36 := rfl
theorem t1_row057_10 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 10 = (((-1 : ℝ) + h ^ 2)) * x 0 + ((-1 / 2 : ℝ) * s) * x 4 + ((-2 : ℝ) * h ^ 2 * s) * x 8 + (-(h)) * x 10 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 14 + ((s + -(h ^ 2 * s)) / (h)) * x 18 + (-(s)) * x 31 + (h) * x 37 := rfl
theorem t1_row057_11 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 11 = ((-1 / 2 : ℝ) * s) * x 5 + ((2 : ℝ) * h ^ 2 * s) * x 7 + (-(h)) * x 11 + (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 13 + ((-(s) + h ^ 2 * s) / (h)) * x 15 + (((-1 : ℝ) + h ^ 2)) * x 21 + (-(s)) * x 32 + (h) * x 38 := rfl
theorem t1_row057_12 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 12 = (((-1 : ℝ) + h ^ 2)) * x 2 + ((1 / 2 : ℝ) * s) * x 6 + (-(h)) * x 12 + ((s + -(h ^ 2 * s)) / (h)) * x 16 + ((s + -(h ^ 2 * s)) / (h)) * x 20 + (((1 : ℝ) + -(h ^ 2))) * x 22 + (-(s)) * x 27 + (-(h)) * x 33 := rfl
theorem t1_row057_13 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 13 = ((-2 : ℝ) * h ^ 2 * s) * x 5 + ((1 / 2 : ℝ) * s) * x 7 + (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 11 + (-(h)) * x 13 + ((-(s) + h ^ 2 * s) / (h)) * x 15 + (((-1 : ℝ) + h ^ 2)) * x 21 + (-(s)) * x 28 + (-(h)) * x 34 := rfl
theorem t1_row057_14 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 14 = (((1 : ℝ) + -(h ^ 2))) * x 0 + ((2 : ℝ) * h ^ 2 * s) * x 4 + ((1 / 2 : ℝ) * s) * x 8 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 10 + (-(h)) * x 14 + ((-(s) + h ^ 2 * s) / (h)) * x 18 + (-(s)) * x 29 + (-(h)) * x 35 := rfl
theorem t1_row057_15 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 15 = (((1 : ℝ) + -(h ^ 2))) * x 5 + (((-1 : ℝ) + h ^ 2)) * x 7 + ((-(s) + h ^ 2 * s) / (h)) * x 11 + ((-(s) + h ^ 2 * s) / (h)) * x 13 + ((-1 / 2 : ℝ) * s) * x 21 + (s) * x 24 + (h) * x 42 := rfl
theorem t1_row057_16 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 16 = ((-2 : ℝ) * s) * x 2 + (((1 : ℝ) + -(h ^ 2))) * x 6 + ((s + -(h ^ 2 * s)) / (h)) * x 12 + (((1 : ℝ) + -(h ^ 2)) / (h)) * x 20 + ((-1 / 2 : ℝ) * s) * x 22 + (s) * x 25 + (h) * x 43 := rfl
theorem t1_row057_17 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 17 = ((2 : ℝ) * s) * x 1 + (((-1 : ℝ) + h ^ 2)) * x 3 + ((s + -(h ^ 2 * s)) / (h)) * x 9 + (((-1 : ℝ) + h ^ 2) / (h)) * x 19 + ((-1 / 2 : ℝ) * s) * x 23 + (s) * x 26 + (h) * x 44 := rfl
theorem t1_row057_18 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 18 = ((1 / 2 : ℝ) * s) * x 0 + (((-1 : ℝ) + h ^ 2)) * x 4 + (((-1 : ℝ) + h ^ 2)) * x 8 + ((s + -(h ^ 2 * s)) / (h)) * x 10 + ((-(s) + h ^ 2 * s) / (h)) * x 14 + (-(h)) * x 39 + (s) * x 45 := rfl
theorem t1_row057_19 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 19 = ((1 / 2 : ℝ) * s) * x 1 + (((1 : ℝ) + -(h ^ 2))) * x 3 + ((-(s) + h ^ 2 * s) / (h)) * x 9 + (((-1 : ℝ) + h ^ 2) / (h)) * x 17 + ((-2 : ℝ) * s) * x 23 + (-(h)) * x 40 + (s) * x 46 := rfl
theorem t1_row057_20 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 20 = ((1 / 2 : ℝ) * s) * x 2 + (((1 : ℝ) + -(h ^ 2))) * x 6 + ((s + -(h ^ 2 * s)) / (h)) * x 12 + (((1 : ℝ) + -(h ^ 2)) / (h)) * x 16 + ((2 : ℝ) * s) * x 22 + (-(h)) * x 41 + (s) * x 47 := rfl
theorem t1_row057_21 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 21 = ((-(s) + h ^ 2 * s) / (h)) * x 5 + ((s + -(h ^ 2 * s)) / (h)) * x 7 + (((-1 : ℝ) + h ^ 2)) * x 11 + (((-1 : ℝ) + h ^ 2)) * x 13 + ((-1 / 2 : ℝ) * s) * x 15 + (-(h)) * x 21 + (h) * x 24 + (-(s)) * x 42 := rfl
theorem t1_row057_22 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 22 = (((1 : ℝ) + -(h ^ 2)) / (h)) * x 2 + ((-(s) + h ^ 2 * s) / (h)) * x 6 + (((1 : ℝ) + -(h ^ 2))) * x 12 + ((-1 / 2 : ℝ) * s) * x 16 + ((2 : ℝ) * s) * x 20 + (-(h)) * x 22 + (h) * x 25 + (-(s)) * x 43 := rfl
theorem t1_row057_23 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 23 = (((-1 : ℝ) + h ^ 2) / (h)) * x 1 + ((s + -(h ^ 2 * s)) / (h)) * x 3 + (((1 : ℝ) + -(h ^ 2))) * x 9 + ((-1 / 2 : ℝ) * s) * x 17 + ((-2 : ℝ) * s) * x 19 + (-(h)) * x 23 + (h) * x 26 + (-(s)) * x 44 := rfl
theorem t1_row057_24 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 24 = (s) * x 15 + (h) * x 21 + (-(h)) * x 24 + ((-(s) + h ^ 2 * s) / (h)) * x 28 + ((-(s) + h ^ 2 * s) / (h)) * x 32 + (((-1 : ℝ) + h ^ 2)) * x 34 + (((1 : ℝ) + -(h ^ 2))) * x 38 + ((1 / 2 : ℝ) * s) * x 42 := rfl
theorem t1_row057_25 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 25 = (s) * x 16 + (h) * x 22 + (-(h)) * x 25 + ((s + -(h ^ 2 * s)) / (h)) * x 27 + (((1 : ℝ) + -(h ^ 2))) * x 33 + ((2 : ℝ) * s) * x 41 + ((1 / 2 : ℝ) * s) * x 43 + (((-1 : ℝ) + h ^ 2) / (h)) * x 47 := rfl
theorem t1_row057_26 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 26 = (s) * x 17 + (h) * x 23 + (-(h)) * x 26 + ((s + -(h ^ 2 * s)) / (h)) * x 30 + (((-1 : ℝ) + h ^ 2)) * x 36 + ((-2 : ℝ) * s) * x 40 + ((1 / 2 : ℝ) * s) * x 44 + (((1 : ℝ) + -(h ^ 2)) / (h)) * x 46 := rfl
theorem t1_row057_27 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 27 = (-(h)) * x 6 + (-(s)) * x 12 + ((s + -(h ^ 2 * s)) / (h)) * x 25 + ((-1 / 2 : ℝ) * s) * x 33 + (((-1 : ℝ) + h ^ 2)) * x 41 + (((1 : ℝ) + -(h ^ 2))) * x 43 + ((s + -(h ^ 2 * s)) / (h)) * x 47 := rfl
theorem t1_row057_28 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 28 = (-(h)) * x 7 + (-(s)) * x 13 + ((-(s) + h ^ 2 * s) / (h)) * x 24 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 32 + ((-1 / 2 : ℝ) * s) * x 34 + ((2 : ℝ) * h ^ 2 * s) * x 38 + (((-1 : ℝ) + h ^ 2)) * x 42 := rfl
theorem t1_row057_29 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 29 = (-(h)) * x 8 + (-(s)) * x 14 + (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 31 + ((-1 / 2 : ℝ) * s) * x 35 + ((-2 : ℝ) * h ^ 2 * s) * x 37 + (((1 : ℝ) + -(h ^ 2))) * x 39 + ((-(s) + h ^ 2 * s) / (h)) * x 45 := rfl
theorem t1_row057_30 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 30 = (h) * x 3 + (-(s)) * x 9 + ((s + -(h ^ 2 * s)) / (h)) * x 26 + ((1 / 2 : ℝ) * s) * x 36 + (((1 : ℝ) + -(h ^ 2))) * x 40 + (((1 : ℝ) + -(h ^ 2))) * x 44 + ((-(s) + h ^ 2 * s) / (h)) * x 46 := rfl
theorem t1_row057_31 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 31 = (h) * x 4 + (-(s)) * x 10 + (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 29 + ((2 : ℝ) * h ^ 2 * s) * x 35 + ((1 / 2 : ℝ) * s) * x 37 + (((-1 : ℝ) + h ^ 2)) * x 39 + ((s + -(h ^ 2 * s)) / (h)) * x 45 := rfl
theorem t1_row057_32 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 32 = (h) * x 5 + (-(s)) * x 11 + ((-(s) + h ^ 2 * s) / (h)) * x 24 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 28 + ((-2 : ℝ) * h ^ 2 * s) * x 34 + ((1 / 2 : ℝ) * s) * x 38 + (((-1 : ℝ) + h ^ 2)) * x 42 := rfl
theorem t1_row057_33 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 33 = (s) * x 6 + (-(h)) * x 12 + (((1 : ℝ) + -(h ^ 2))) * x 25 + ((-1 / 2 : ℝ) * s) * x 27 + (-(h)) * x 33 + ((s + -(h ^ 2 * s)) / (h)) * x 41 + ((-(s) + h ^ 2 * s) / (h)) * x 43 + (((1 : ℝ) + -(h ^ 2))) * x 47 := rfl
theorem t1_row057_34 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 34 = (s) * x 7 + (-(h)) * x 13 + (((-1 : ℝ) + h ^ 2)) * x 24 + ((-1 / 2 : ℝ) * s) * x 28 + ((-2 : ℝ) * h ^ 2 * s) * x 32 + (-(h)) * x 34 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 38 + ((s + -(h ^ 2 * s)) / (h)) * x 42 := rfl
theorem t1_row057_35 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 35 = (s) * x 8 + (-(h)) * x 14 + ((-1 / 2 : ℝ) * s) * x 29 + ((2 : ℝ) * h ^ 2 * s) * x 31 + (-(h)) * x 35 + (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 37 + ((-(s) + h ^ 2 * s) / (h)) * x 39 + (((-1 : ℝ) + h ^ 2)) * x 45 := rfl
theorem t1_row057_36 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 36 = (s) * x 3 + (h) * x 9 + (((-1 : ℝ) + h ^ 2)) * x 26 + ((1 / 2 : ℝ) * s) * x 30 + (-(h)) * x 36 + ((s + -(h ^ 2 * s)) / (h)) * x 40 + ((s + -(h ^ 2 * s)) / (h)) * x 44 + (((1 : ℝ) + -(h ^ 2))) * x 46 := rfl
theorem t1_row057_37 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 37 = (s) * x 4 + (h) * x 10 + ((-2 : ℝ) * h ^ 2 * s) * x 29 + ((1 / 2 : ℝ) * s) * x 31 + (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 35 + (-(h)) * x 37 + ((-(s) + h ^ 2 * s) / (h)) * x 39 + (((-1 : ℝ) + h ^ 2)) * x 45 := rfl
theorem t1_row057_38 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 38 = (s) * x 5 + (h) * x 11 + (((1 : ℝ) + -(h ^ 2))) * x 24 + ((2 : ℝ) * h ^ 2 * s) * x 28 + ((1 / 2 : ℝ) * s) * x 32 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 34 + (-(h)) * x 38 + ((-(s) + h ^ 2 * s) / (h)) * x 42 := rfl
theorem t1_row057_39 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 39 = (-(s)) * x 0 + (-(h)) * x 18 + (((1 : ℝ) + -(h ^ 2))) * x 29 + (((-1 : ℝ) + h ^ 2)) * x 31 + ((-(s) + h ^ 2 * s) / (h)) * x 35 + ((-(s) + h ^ 2 * s) / (h)) * x 37 + ((-1 / 2 : ℝ) * s) * x 45 := rfl
theorem t1_row057_40 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 40 = (-(s)) * x 1 + (-(h)) * x 19 + ((-2 : ℝ) * s) * x 26 + (((1 : ℝ) + -(h ^ 2))) * x 30 + ((s + -(h ^ 2 * s)) / (h)) * x 36 + (((1 : ℝ) + -(h ^ 2)) / (h)) * x 44 + ((-1 / 2 : ℝ) * s) * x 46 := rfl
theorem t1_row057_41 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 41 = (-(s)) * x 2 + (-(h)) * x 20 + ((2 : ℝ) * s) * x 25 + (((-1 : ℝ) + h ^ 2)) * x 27 + ((s + -(h ^ 2 * s)) / (h)) * x 33 + (((-1 : ℝ) + h ^ 2) / (h)) * x 43 + ((-1 / 2 : ℝ) * s) * x 47 := rfl
theorem t1_row057_42 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 42 = (h) * x 15 + (-(s)) * x 21 + ((1 / 2 : ℝ) * s) * x 24 + (((-1 : ℝ) + h ^ 2)) * x 28 + (((-1 : ℝ) + h ^ 2)) * x 32 + ((s + -(h ^ 2 * s)) / (h)) * x 34 + ((-(s) + h ^ 2 * s) / (h)) * x 38 := rfl
theorem t1_row057_43 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 43 = (h) * x 16 + (-(s)) * x 22 + ((1 / 2 : ℝ) * s) * x 25 + (((1 : ℝ) + -(h ^ 2))) * x 27 + ((-(s) + h ^ 2 * s) / (h)) * x 33 + (((-1 : ℝ) + h ^ 2) / (h)) * x 41 + ((-2 : ℝ) * s) * x 47 := rfl
theorem t1_row057_44 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 44 = (h) * x 17 + (-(s)) * x 23 + ((1 / 2 : ℝ) * s) * x 26 + (((1 : ℝ) + -(h ^ 2))) * x 30 + ((s + -(h ^ 2 * s)) / (h)) * x 36 + (((1 : ℝ) + -(h ^ 2)) / (h)) * x 40 + ((2 : ℝ) * s) * x 46 := rfl
theorem t1_row057_45 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 45 = (-(h)) * x 0 + (s) * x 18 + ((-(s) + h ^ 2 * s) / (h)) * x 29 + ((s + -(h ^ 2 * s)) / (h)) * x 31 + (((-1 : ℝ) + h ^ 2)) * x 35 + (((-1 : ℝ) + h ^ 2)) * x 37 + ((-1 / 2 : ℝ) * s) * x 39 + (-(h)) * x 45 := rfl
theorem t1_row057_46 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 46 = (-(h)) * x 1 + (s) * x 19 + (((1 : ℝ) + -(h ^ 2)) / (h)) * x 26 + ((-(s) + h ^ 2 * s) / (h)) * x 30 + (((1 : ℝ) + -(h ^ 2))) * x 36 + ((-1 / 2 : ℝ) * s) * x 40 + ((2 : ℝ) * s) * x 44 + (-(h)) * x 46 := rfl
theorem t1_row057_47 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 47 = (-(h)) * x 2 + (s) * x 20 + (((-1 : ℝ) + h ^ 2) / (h)) * x 25 + ((s + -(h ^ 2 * s)) / (h)) * x 27 + (((1 : ℝ) + -(h ^ 2))) * x 33 + ((-1 / 2 : ℝ) * s) * x 41 + ((-2 : ℝ) * s) * x 43 + (-(h)) * x 47 := rfl
theorem td1_row057_0 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 0 = ((-1 : ℝ)) * x 0 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 4 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 8 + ((2 : ℝ) * h) * x 10 + ((-2 : ℝ) * h) * x 14 + ((-1 / 2 : ℝ) * h / (s)) * x 18 + (h / (s)) * x 39 + ((-1 : ℝ)) * x 45 := rfl
theorem td1_row057_1 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 1 = ((-1 : ℝ)) * x 1 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 3 + ((-2 : ℝ) * h) * x 9 + ((-2 : ℝ) * h / (s)) * x 17 + ((-1 / 2 : ℝ) * h / (s)) * x 19 + (((1 : ℝ) + h ^ 2) / (h ^ 2)) * x 23 + (h / (s)) * x 40 + ((-1 : ℝ)) * x 46 := rfl
theorem td1_row057_2 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 2 = ((-1 : ℝ)) * x 2 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 6 + ((2 : ℝ) * h) * x 12 + ((2 : ℝ) * h / (s)) * x 16 + ((-1 / 2 : ℝ) * h / (s)) * x 20 + (((-1 : ℝ) + -(h ^ 2)) / (h ^ 2)) * x 22 + (h / (s)) * x 41 + ((-1 : ℝ)) * x 47 := rfl
theorem td1_row057_3 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 3 = ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 1 + ((1 / 2 : ℝ) * h / (s)) * x 9 + ((2 : ℝ) * h) * x 17 + ((-2 : ℝ) * h) * x 19 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 23 + ((1 : ℝ)) * x 30 + (-(h) / (s)) * x 36 := rfl
theorem td1_row057_4 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 4 = ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 0 + (((1 : ℝ) + -(h ^ 2) + (6 : ℝ) * h ^ 4) / (h ^ 2)) * x 8 + ((1 / 2 : ℝ) * h / (s)) * x 10 + (((4 : ℝ) * h + (-6 : ℝ) * h ^ 3) / (s)) * x 14 + ((2 : ℝ) * h) * x 18 + ((1 : ℝ)) * x 31 + (-(h) / (s)) * x 37 := rfl
theorem td1_row057_5 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 5 = (((-1 : ℝ) + h ^ 2 + (-6 : ℝ) * h ^ 4) / (h ^ 2)) * x 7 + ((1 / 2 : ℝ) * h / (s)) * x 11 + (((-4 : ℝ) * h + (6 : ℝ) * h ^ 3) / (s)) * x 13 + ((-2 : ℝ) * h) * x 15 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 21 + ((1 : ℝ)) * x 32 + (-(h) / (s)) * x 38 := rfl
theorem td1_row057_6 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 6 = ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 2 + ((-1 / 2 : ℝ) * h / (s)) * x 12 + ((-2 : ℝ) * h) * x 16 + ((-2 : ℝ) * h) * x 20 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 22 + ((-1 : ℝ)) * x 27 + (-(h) / (s)) * x 33 := rfl
theorem td1_row057_7 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 7 = (((-1 : ℝ) + h ^ 2 + (-6 : ℝ) * h ^ 4) / (h ^ 2)) * x 5 + (((4 : ℝ) * h + (-6 : ℝ) * h ^ 3) / (s)) * x 11 + ((-1 / 2 : ℝ) * h / (s)) * x 13 + ((2 : ℝ) * h) * x 15 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 21 + ((-1 : ℝ)) * x 28 + (-(h) / (s)) * x 34 := rfl
theorem td1_row057_8 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 8 = ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 0 + (((1 : ℝ) + -(h ^ 2) + (6 : ℝ) * h ^ 4) / (h ^ 2)) * x 4 + (((-4 : ℝ) * h + (6 : ℝ) * h ^ 3) / (s)) * x 10 + ((-1 / 2 : ℝ) * h / (s)) * x 14 + ((2 : ℝ) * h) * x 18 + ((-1 : ℝ)) * x 29 + (-(h) / (s)) * x 35 := rfl
theorem td1_row057_9 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 9 = ((-2 : ℝ) * h) * x 1 + ((1 / 2 : ℝ) * h / (s)) * x 3 + ((-1 : ℝ)) * x 9 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 17 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 19 + ((-2 : ℝ) * h) * x 23 + (h / (s)) * x 30 + ((1 : ℝ)) * x 36 := rfl
theorem td1_row057_10 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 10 = ((2 : ℝ) * h) * x 0 + ((1 / 2 : ℝ) * h / (s)) * x 4 + (((-4 : ℝ) * h + (6 : ℝ) * h ^ 3) / (s)) * x 8 + ((-1 : ℝ)) * x 10 + (((1 : ℝ) + -(h ^ 2) + (6 : ℝ) * h ^ 4) / (h ^ 2)) * x 14 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 18 + (h / (s)) * x 31 + ((1 : ℝ)) * x 37 := rfl
theorem td1_row057_11 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 11 = ((1 / 2 : ℝ) * h / (s)) * x 5 + (((4 : ℝ) * h + (-6 : ℝ) * h ^ 3) / (s)) * x 7 + ((-1 : ℝ)) * x 11 + (((-1 : ℝ) + h ^ 2 + (-6 : ℝ) * h ^ 4) / (h ^ 2)) * x 13 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 15 + ((2 : ℝ) * h) * x 21 + (h / (s)) * x 32 + ((1 : ℝ)) * x 38 := rfl
theorem td1_row057_12 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 12 = ((2 : ℝ) * h) * x 2 + ((-1 / 2 : ℝ) * h / (s)) * x 6 + ((-1 : ℝ)) * x 12 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 16 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 20 + ((-2 : ℝ) * h) * x 22 + (h / (s)) * x 27 + ((-1 : ℝ)) * x 33 := rfl
theorem td1_row057_13 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 13 = (((-4 : ℝ) * h + (6 : ℝ) * h ^ 3) / (s)) * x 5 + ((-1 / 2 : ℝ) * h / (s)) * x 7 + (((-1 : ℝ) + h ^ 2 + (-6 : ℝ) * h ^ 4) / (h ^ 2)) * x 11 + ((-1 : ℝ)) * x 13 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 15 + ((2 : ℝ) * h) * x 21 + (h / (s)) * x 28 + ((-1 : ℝ)) * x 34 := rfl
theorem td1_row057_14 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 14 = ((-2 : ℝ) * h) * x 0 + (((4 : ℝ) * h + (-6 : ℝ) * h ^ 3) / (s)) * x 4 + ((-1 / 2 : ℝ) * h / (s)) * x 8 + (((1 : ℝ) + -(h ^ 2) + (6 : ℝ) * h ^ 4) / (h ^ 2)) * x 10 + ((-1 : ℝ)) * x 14 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 18 + (h / (s)) * x 29 + ((-1 : ℝ)) * x 35 := rfl
theorem td1_row057_15 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 15 = ((-2 : ℝ) * h) * x 5 + ((2 : ℝ) * h) * x 7 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 11 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 13 + ((1 / 2 : ℝ) * h / (s)) * x 21 + (-(h) / (s)) * x 24 + ((1 : ℝ)) * x 42 := rfl
theorem td1_row057_16 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 16 = ((2 : ℝ) * h / (s)) * x 2 + ((-2 : ℝ) * h) * x 6 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 12 + (((-1 : ℝ) + -(h ^ 2)) / (h ^ 2)) * x 20 + ((1 / 2 : ℝ) * h / (s)) * x 22 + (-(h) / (s)) * x 25 + ((1 : ℝ)) * x 43 := rfl
theorem td1_row057_17 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 17 = ((-2 : ℝ) * h / (s)) * x 1 + ((2 : ℝ) * h) * x 3 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 9 + (((1 : ℝ) + h ^ 2) / (h ^ 2)) * x 19 + ((1 / 2 : ℝ) * h / (s)) * x 23 + (-(h) / (s)) * x 26 + ((1 : ℝ)) * x 44 := rfl
theorem td1_row057_18 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 18 = ((-1 / 2 : ℝ) * h / (s)) * x 0 + ((2 : ℝ) * h) * x 4 + ((2 : ℝ) * h) * x 8 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 10 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 14 + ((-1 : ℝ)) * x 39 + (-(h) / (s)) * x 45 := rfl
theorem td1_row057_19 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 19 = ((-1 / 2 : ℝ) * h / (s)) * x 1 + ((-2 : ℝ) * h) * x 3 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 9 + (((1 : ℝ) + h ^ 2) / (h ^ 2)) * x 17 + ((2 : ℝ) * h / (s)) * x 23 + ((-1 : ℝ)) * x 40 + (-(h) / (s)) * x 46 := rfl
theorem td1_row057_20 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 20 = ((-1 / 2 : ℝ) * h / (s)) * x 2 + ((-2 : ℝ) * h) * x 6 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 12 + (((-1 : ℝ) + -(h ^ 2)) / (h ^ 2)) * x 16 + ((-2 : ℝ) * h / (s)) * x 22 + ((-1 : ℝ)) * x 41 + (-(h) / (s)) * x 47 := rfl
theorem td1_row057_21 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 21 = ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 5 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 7 + ((2 : ℝ) * h) * x 11 + ((2 : ℝ) * h) * x 13 + ((1 / 2 : ℝ) * h / (s)) * x 15 + ((-1 : ℝ)) * x 21 + ((1 : ℝ)) * x 24 + (h / (s)) * x 42 := rfl
theorem td1_row057_22 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 22 = (((-1 : ℝ) + -(h ^ 2)) / (h ^ 2)) * x 2 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 6 + ((-2 : ℝ) * h) * x 12 + ((1 / 2 : ℝ) * h / (s)) * x 16 + ((-2 : ℝ) * h / (s)) * x 20 + ((-1 : ℝ)) * x 22 + ((1 : ℝ)) * x 25 + (h / (s)) * x 43 := rfl
theorem td1_row057_23 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 23 = (((1 : ℝ) + h ^ 2) / (h ^ 2)) * x 1 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 3 + ((-2 : ℝ) * h) * x 9 + ((1 / 2 : ℝ) * h / (s)) * x 17 + ((2 : ℝ) * h / (s)) * x 19 + ((-1 : ℝ)) * x 23 + ((1 : ℝ)) * x 26 + (h / (s)) * x 44 := rfl
theorem td1_row057_24 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 24 = (-(h) / (s)) * x 15 + ((1 : ℝ)) * x 21 + ((-1 : ℝ)) * x 24 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 28 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 32 + ((2 : ℝ) * h) * x 34 + ((-2 : ℝ) * h) * x 38 + ((-1 / 2 : ℝ) * h / (s)) * x 42 := rfl
theorem td1_row057_25 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 25 = (-(h) / (s)) * x 16 + ((1 : ℝ)) * x 22 + ((-1 : ℝ)) * x 25 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 27 + ((-2 : ℝ) * h) * x 33 + ((-2 : ℝ) * h / (s)) * x 41 + ((-1 / 2 : ℝ) * h / (s)) * x 43 + (((1 : ℝ) + h ^ 2) / (h ^ 2)) * x 47 := rfl
theorem td1_row057_26 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 26 = (-(h) / (s)) * x 17 + ((1 : ℝ)) * x 23 + ((-1 : ℝ)) * x 26 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 30 + ((2 : ℝ) * h) * x 36 + ((2 : ℝ) * h / (s)) * x 40 + ((-1 / 2 : ℝ) * h / (s)) * x 44 + (((-1 : ℝ) + -(h ^ 2)) / (h ^ 2)) * x 46 := rfl
theorem td1_row057_27 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 27 = ((-1 : ℝ)) * x 6 + (h / (s)) * x 12 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 25 + ((1 / 2 : ℝ) * h / (s)) * x 33 + ((2 : ℝ) * h) * x 41 + ((-2 : ℝ) * h) * x 43 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 47 := rfl
theorem td1_row057_28 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 28 = ((-1 : ℝ)) * x 7 + (h / (s)) * x 13 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 24 + (((1 : ℝ) + -(h ^ 2) + (6 : ℝ) * h ^ 4) / (h ^ 2)) * x 32 + ((1 / 2 : ℝ) * h / (s)) * x 34 + (((4 : ℝ) * h + (-6 : ℝ) * h ^ 3) / (s)) * x 38 + ((2 : ℝ) * h) * x 42 := rfl
theorem td1_row057_29 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 29 = ((-1 : ℝ)) * x 8 + (h / (s)) * x 14 + (((-1 : ℝ) + h ^ 2 + (-6 : ℝ) * h ^ 4) / (h ^ 2)) * x 31 + ((1 / 2 : ℝ) * h / (s)) * x 35 + (((-4 : ℝ) * h + (6 : ℝ) * h ^ 3) / (s)) * x 37 + ((-2 : ℝ) * h) * x 39 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 45 := rfl
theorem td1_row057_30 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 30 = ((1 : ℝ)) * x 3 + (h / (s)) * x 9 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 26 + ((-1 / 2 : ℝ) * h / (s)) * x 36 + ((-2 : ℝ) * h) * x 40 + ((-2 : ℝ) * h) * x 44 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 46 := rfl
theorem td1_row057_31 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 31 = ((1 : ℝ)) * x 4 + (h / (s)) * x 10 + (((-1 : ℝ) + h ^ 2 + (-6 : ℝ) * h ^ 4) / (h ^ 2)) * x 29 + (((4 : ℝ) * h + (-6 : ℝ) * h ^ 3) / (s)) * x 35 + ((-1 / 2 : ℝ) * h / (s)) * x 37 + ((2 : ℝ) * h) * x 39 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 45 := rfl
theorem td1_row057_32 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 32 = ((1 : ℝ)) * x 5 + (h / (s)) * x 11 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 24 + (((1 : ℝ) + -(h ^ 2) + (6 : ℝ) * h ^ 4) / (h ^ 2)) * x 28 + (((-4 : ℝ) * h + (6 : ℝ) * h ^ 3) / (s)) * x 34 + ((-1 / 2 : ℝ) * h / (s)) * x 38 + ((2 : ℝ) * h) * x 42 := rfl
theorem td1_row057_33 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 33 = (-(h) / (s)) * x 6 + ((-1 : ℝ)) * x 12 + ((-2 : ℝ) * h) * x 25 + ((1 / 2 : ℝ) * h / (s)) * x 27 + ((-1 : ℝ)) * x 33 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 41 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 43 + ((-2 : ℝ) * h) * x 47 := rfl
theorem td1_row057_34 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 34 = (-(h) / (s)) * x 7 + ((-1 : ℝ)) * x 13 + ((2 : ℝ) * h) * x 24 + ((1 / 2 : ℝ) * h / (s)) * x 28 + (((-4 : ℝ) * h + (6 : ℝ) * h ^ 3) / (s)) * x 32 + ((-1 : ℝ)) * x 34 + (((1 : ℝ) + -(h ^ 2) + (6 : ℝ) * h ^ 4) / (h ^ 2)) * x 38 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 42 := rfl
theorem td1_row057_35 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 35 = (-(h) / (s)) * x 8 + ((-1 : ℝ)) * x 14 + ((1 / 2 : ℝ) * h / (s)) * x 29 + (((4 : ℝ) * h + (-6 : ℝ) * h ^ 3) / (s)) * x 31 + ((-1 : ℝ)) * x 35 + (((-1 : ℝ) + h ^ 2 + (-6 : ℝ) * h ^ 4) / (h ^ 2)) * x 37 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 39 + ((2 : ℝ) * h) * x 45 := rfl
theorem td1_row057_36 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 36 = (-(h) / (s)) * x 3 + ((1 : ℝ)) * x 9 + ((2 : ℝ) * h) * x 26 + ((-1 / 2 : ℝ) * h / (s)) * x 30 + ((-1 : ℝ)) * x 36 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 40 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 44 + ((-2 : ℝ) * h) * x 46 := rfl
theorem td1_row057_37 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 37 = (-(h) / (s)) * x 4 + ((1 : ℝ)) * x 10 + (((-4 : ℝ) * h + (6 : ℝ) * h ^ 3) / (s)) * x 29 + ((-1 / 2 : ℝ) * h / (s)) * x 31 + (((-1 : ℝ) + h ^ 2 + (-6 : ℝ) * h ^ 4) / (h ^ 2)) * x 35 + ((-1 : ℝ)) * x 37 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 39 + ((2 : ℝ) * h) * x 45 := rfl
theorem td1_row057_38 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 38 = (-(h) / (s)) * x 5 + ((1 : ℝ)) * x 11 + ((-2 : ℝ) * h) * x 24 + (((4 : ℝ) * h + (-6 : ℝ) * h ^ 3) / (s)) * x 28 + ((-1 / 2 : ℝ) * h / (s)) * x 32 + (((1 : ℝ) + -(h ^ 2) + (6 : ℝ) * h ^ 4) / (h ^ 2)) * x 34 + ((-1 : ℝ)) * x 38 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 42 := rfl
theorem td1_row057_39 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 39 = (h / (s)) * x 0 + ((-1 : ℝ)) * x 18 + ((-2 : ℝ) * h) * x 29 + ((2 : ℝ) * h) * x 31 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 35 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 37 + ((1 / 2 : ℝ) * h / (s)) * x 45 := rfl
theorem td1_row057_40 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 40 = (h / (s)) * x 1 + ((-1 : ℝ)) * x 19 + ((2 : ℝ) * h / (s)) * x 26 + ((-2 : ℝ) * h) * x 30 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 36 + (((-1 : ℝ) + -(h ^ 2)) / (h ^ 2)) * x 44 + ((1 / 2 : ℝ) * h / (s)) * x 46 := rfl
theorem td1_row057_41 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 41 = (h / (s)) * x 2 + ((-1 : ℝ)) * x 20 + ((-2 : ℝ) * h / (s)) * x 25 + ((2 : ℝ) * h) * x 27 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 33 + (((1 : ℝ) + h ^ 2) / (h ^ 2)) * x 43 + ((1 / 2 : ℝ) * h / (s)) * x 47 := rfl
theorem td1_row057_42 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 42 = ((1 : ℝ)) * x 15 + (h / (s)) * x 21 + ((-1 / 2 : ℝ) * h / (s)) * x 24 + ((2 : ℝ) * h) * x 28 + ((2 : ℝ) * h) * x 32 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 34 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 38 := rfl
theorem td1_row057_43 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 43 = ((1 : ℝ)) * x 16 + (h / (s)) * x 22 + ((-1 / 2 : ℝ) * h / (s)) * x 25 + ((-2 : ℝ) * h) * x 27 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 33 + (((1 : ℝ) + h ^ 2) / (h ^ 2)) * x 41 + ((2 : ℝ) * h / (s)) * x 47 := rfl
theorem td1_row057_44 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 44 = ((1 : ℝ)) * x 17 + (h / (s)) * x 23 + ((-1 / 2 : ℝ) * h / (s)) * x 26 + ((-2 : ℝ) * h) * x 30 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 36 + (((-1 : ℝ) + -(h ^ 2)) / (h ^ 2)) * x 40 + ((-2 : ℝ) * h / (s)) * x 46 := rfl
theorem td1_row057_45 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 45 = ((-1 : ℝ)) * x 0 + (-(h) / (s)) * x 18 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 29 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 31 + ((2 : ℝ) * h) * x 35 + ((2 : ℝ) * h) * x 37 + ((1 / 2 : ℝ) * h / (s)) * x 39 + ((-1 : ℝ)) * x 45 := rfl
theorem td1_row057_46 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 46 = ((-1 : ℝ)) * x 1 + (-(h) / (s)) * x 19 + (((-1 : ℝ) + -(h ^ 2)) / (h ^ 2)) * x 26 + ((s + (2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 30 + ((-2 : ℝ) * h) * x 36 + ((1 / 2 : ℝ) * h / (s)) * x 40 + ((-2 : ℝ) * h / (s)) * x 44 + ((-1 : ℝ)) * x 46 := rfl
theorem td1_row057_47 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 47 = ((-1 : ℝ)) * x 2 + (-(h) / (s)) * x 20 + (((1 : ℝ) + h ^ 2) / (h ^ 2)) * x 25 + ((-(s) + (-2 : ℝ) * h ^ 2 * s) / (h ^ 2)) * x 27 + ((-2 : ℝ) * h) * x 33 + ((1 / 2 : ℝ) * h / (s)) * x 41 + ((2 : ℝ) * h / (s)) * x 43 + ((-1 : ℝ)) * x 47 := rfl

/-! ### Rows of the two accepted056 C1 masks -/

theorem masku_row057_0 (x : Fin 24 → ℝ) : maskU1056 x 0 = x 0 := rfl
theorem masku_row057_1 (x : Fin 24 → ℝ) : maskU1056 x 1 = 0 := rfl
theorem masku_row057_2 (x : Fin 24 → ℝ) : maskU1056 x 2 = 0 := rfl
theorem masku_row057_3 (x : Fin 24 → ℝ) : maskU1056 x 3 = 0 := rfl
theorem masku_row057_4 (x : Fin 24 → ℝ) : maskU1056 x 4 = x 4 := rfl
theorem masku_row057_5 (x : Fin 24 → ℝ) : maskU1056 x 5 = 0 := rfl
theorem masku_row057_6 (x : Fin 24 → ℝ) : maskU1056 x 6 = 0 := rfl
theorem masku_row057_7 (x : Fin 24 → ℝ) : maskU1056 x 7 = 0 := rfl
theorem masku_row057_8 (x : Fin 24 → ℝ) : maskU1056 x 8 = x 8 := rfl
theorem masku_row057_9 (x : Fin 24 → ℝ) : maskU1056 x 9 = 0 := rfl
theorem masku_row057_10 (x : Fin 24 → ℝ) : maskU1056 x 10 = x 10 := rfl
theorem masku_row057_11 (x : Fin 24 → ℝ) : maskU1056 x 11 = 0 := rfl
theorem masku_row057_12 (x : Fin 24 → ℝ) : maskU1056 x 12 = 0 := rfl
theorem masku_row057_13 (x : Fin 24 → ℝ) : maskU1056 x 13 = 0 := rfl
theorem masku_row057_14 (x : Fin 24 → ℝ) : maskU1056 x 14 = x 14 := rfl
theorem masku_row057_15 (x : Fin 24 → ℝ) : maskU1056 x 15 = 0 := rfl
theorem masku_row057_16 (x : Fin 24 → ℝ) : maskU1056 x 16 = 0 := rfl
theorem masku_row057_17 (x : Fin 24 → ℝ) : maskU1056 x 17 = 0 := rfl
theorem masku_row057_18 (x : Fin 24 → ℝ) : maskU1056 x 18 = x 18 := rfl
theorem masku_row057_19 (x : Fin 24 → ℝ) : maskU1056 x 19 = 0 := rfl
theorem masku_row057_20 (x : Fin 24 → ℝ) : maskU1056 x 20 = 0 := rfl
theorem masku_row057_21 (x : Fin 24 → ℝ) : maskU1056 x 21 = 0 := rfl
theorem masku_row057_22 (x : Fin 24 → ℝ) : maskU1056 x 22 = 0 := rfl
theorem masku_row057_23 (x : Fin 24 → ℝ) : maskU1056 x 23 = 0 := rfl
theorem maskv_row057_0 (x : Fin 24 → ℝ) : maskV1056 x 0 = 0 := rfl
theorem maskv_row057_1 (x : Fin 24 → ℝ) : maskV1056 x 1 = 0 := rfl
theorem maskv_row057_2 (x : Fin 24 → ℝ) : maskV1056 x 2 = 0 := rfl
theorem maskv_row057_3 (x : Fin 24 → ℝ) : maskV1056 x 3 = 0 := rfl
theorem maskv_row057_4 (x : Fin 24 → ℝ) : maskV1056 x 4 = 0 := rfl
theorem maskv_row057_5 (x : Fin 24 → ℝ) : maskV1056 x 5 = x 5 := rfl
theorem maskv_row057_6 (x : Fin 24 → ℝ) : maskV1056 x 6 = 0 := rfl
theorem maskv_row057_7 (x : Fin 24 → ℝ) : maskV1056 x 7 = x 7 := rfl
theorem maskv_row057_8 (x : Fin 24 → ℝ) : maskV1056 x 8 = 0 := rfl
theorem maskv_row057_9 (x : Fin 24 → ℝ) : maskV1056 x 9 = 0 := rfl
theorem maskv_row057_10 (x : Fin 24 → ℝ) : maskV1056 x 10 = 0 := rfl
theorem maskv_row057_11 (x : Fin 24 → ℝ) : maskV1056 x 11 = x 11 := rfl
theorem maskv_row057_12 (x : Fin 24 → ℝ) : maskV1056 x 12 = 0 := rfl
theorem maskv_row057_13 (x : Fin 24 → ℝ) : maskV1056 x 13 = x 13 := rfl
theorem maskv_row057_14 (x : Fin 24 → ℝ) : maskV1056 x 14 = 0 := rfl
theorem maskv_row057_15 (x : Fin 24 → ℝ) : maskV1056 x 15 = x 15 := rfl
theorem maskv_row057_16 (x : Fin 24 → ℝ) : maskV1056 x 16 = 0 := rfl
theorem maskv_row057_17 (x : Fin 24 → ℝ) : maskV1056 x 17 = 0 := rfl
theorem maskv_row057_18 (x : Fin 24 → ℝ) : maskV1056 x 18 = 0 := rfl
theorem maskv_row057_19 (x : Fin 24 → ℝ) : maskV1056 x 19 = 0 := rfl
theorem maskv_row057_20 (x : Fin 24 → ℝ) : maskV1056 x 20 = 0 := rfl
theorem maskv_row057_21 (x : Fin 24 → ℝ) : maskV1056 x 21 = x 21 := rfl
theorem maskv_row057_22 (x : Fin 24 → ℝ) : maskV1056 x 22 = 0 := rfl
theorem maskv_row057_23 (x : Fin 24 → ℝ) : maskV1056 x 23 = 0 := rfl

/-! ### The C1-masked concatenation as one frozen sparse `Fin 48` function -/

noncomputable def wC1057 (u v : Fin 24 → ℝ) : Fin 48 → ℝ := fun a =>
  match (a : ℕ) with
  | 0 => u 0
  | 4 => u 4
  | 8 => u 8
  | 10 => u 10
  | 14 => u 14
  | 18 => u 18
  | 29 => v 5
  | 31 => v 7
  | 35 => v 11
  | 37 => v 13
  | 39 => v 15
  | 45 => v 21
  | _ => 0

theorem cat_mask_wC1057 (u v : Fin 24 → ℝ) :
    cat055 (maskU1056 u) (maskV1056 v) = wC1057 u v := by
  funext a
  fin_cases a <;> rfl

theorem wc1_row057_0 (u v : Fin 24 → ℝ) : wC1057 u v 0 = u 0 := rfl
theorem wc1_row057_1 (u v : Fin 24 → ℝ) : wC1057 u v 1 = 0 := rfl
theorem wc1_row057_2 (u v : Fin 24 → ℝ) : wC1057 u v 2 = 0 := rfl
theorem wc1_row057_3 (u v : Fin 24 → ℝ) : wC1057 u v 3 = 0 := rfl
theorem wc1_row057_4 (u v : Fin 24 → ℝ) : wC1057 u v 4 = u 4 := rfl
theorem wc1_row057_5 (u v : Fin 24 → ℝ) : wC1057 u v 5 = 0 := rfl
theorem wc1_row057_6 (u v : Fin 24 → ℝ) : wC1057 u v 6 = 0 := rfl
theorem wc1_row057_7 (u v : Fin 24 → ℝ) : wC1057 u v 7 = 0 := rfl
theorem wc1_row057_8 (u v : Fin 24 → ℝ) : wC1057 u v 8 = u 8 := rfl
theorem wc1_row057_9 (u v : Fin 24 → ℝ) : wC1057 u v 9 = 0 := rfl
theorem wc1_row057_10 (u v : Fin 24 → ℝ) : wC1057 u v 10 = u 10 := rfl
theorem wc1_row057_11 (u v : Fin 24 → ℝ) : wC1057 u v 11 = 0 := rfl
theorem wc1_row057_12 (u v : Fin 24 → ℝ) : wC1057 u v 12 = 0 := rfl
theorem wc1_row057_13 (u v : Fin 24 → ℝ) : wC1057 u v 13 = 0 := rfl
theorem wc1_row057_14 (u v : Fin 24 → ℝ) : wC1057 u v 14 = u 14 := rfl
theorem wc1_row057_15 (u v : Fin 24 → ℝ) : wC1057 u v 15 = 0 := rfl
theorem wc1_row057_16 (u v : Fin 24 → ℝ) : wC1057 u v 16 = 0 := rfl
theorem wc1_row057_17 (u v : Fin 24 → ℝ) : wC1057 u v 17 = 0 := rfl
theorem wc1_row057_18 (u v : Fin 24 → ℝ) : wC1057 u v 18 = u 18 := rfl
theorem wc1_row057_19 (u v : Fin 24 → ℝ) : wC1057 u v 19 = 0 := rfl
theorem wc1_row057_20 (u v : Fin 24 → ℝ) : wC1057 u v 20 = 0 := rfl
theorem wc1_row057_21 (u v : Fin 24 → ℝ) : wC1057 u v 21 = 0 := rfl
theorem wc1_row057_22 (u v : Fin 24 → ℝ) : wC1057 u v 22 = 0 := rfl
theorem wc1_row057_23 (u v : Fin 24 → ℝ) : wC1057 u v 23 = 0 := rfl
theorem wc1_row057_24 (u v : Fin 24 → ℝ) : wC1057 u v 24 = 0 := rfl
theorem wc1_row057_25 (u v : Fin 24 → ℝ) : wC1057 u v 25 = 0 := rfl
theorem wc1_row057_26 (u v : Fin 24 → ℝ) : wC1057 u v 26 = 0 := rfl
theorem wc1_row057_27 (u v : Fin 24 → ℝ) : wC1057 u v 27 = 0 := rfl
theorem wc1_row057_28 (u v : Fin 24 → ℝ) : wC1057 u v 28 = 0 := rfl
theorem wc1_row057_29 (u v : Fin 24 → ℝ) : wC1057 u v 29 = v 5 := rfl
theorem wc1_row057_30 (u v : Fin 24 → ℝ) : wC1057 u v 30 = 0 := rfl
theorem wc1_row057_31 (u v : Fin 24 → ℝ) : wC1057 u v 31 = v 7 := rfl
theorem wc1_row057_32 (u v : Fin 24 → ℝ) : wC1057 u v 32 = 0 := rfl
theorem wc1_row057_33 (u v : Fin 24 → ℝ) : wC1057 u v 33 = 0 := rfl
theorem wc1_row057_34 (u v : Fin 24 → ℝ) : wC1057 u v 34 = 0 := rfl
theorem wc1_row057_35 (u v : Fin 24 → ℝ) : wC1057 u v 35 = v 11 := rfl
theorem wc1_row057_36 (u v : Fin 24 → ℝ) : wC1057 u v 36 = 0 := rfl
theorem wc1_row057_37 (u v : Fin 24 → ℝ) : wC1057 u v 37 = v 13 := rfl
theorem wc1_row057_38 (u v : Fin 24 → ℝ) : wC1057 u v 38 = 0 := rfl
theorem wc1_row057_39 (u v : Fin 24 → ℝ) : wC1057 u v 39 = v 15 := rfl
theorem wc1_row057_40 (u v : Fin 24 → ℝ) : wC1057 u v 40 = 0 := rfl
theorem wc1_row057_41 (u v : Fin 24 → ℝ) : wC1057 u v 41 = 0 := rfl
theorem wc1_row057_42 (u v : Fin 24 → ℝ) : wC1057 u v 42 = 0 := rfl
theorem wc1_row057_43 (u v : Fin 24 → ℝ) : wC1057 u v 43 = 0 := rfl
theorem wc1_row057_44 (u v : Fin 24 → ℝ) : wC1057 u v 44 = 0 := rfl
theorem wc1_row057_45 (u v : Fin 24 → ℝ) : wC1057 u v 45 = v 21 := rfl
theorem wc1_row057_46 (u v : Fin 24 → ℝ) : wC1057 u v 46 = 0 := rfl
theorem wc1_row057_47 (u v : Fin 24 → ℝ) : wC1057 u v 47 = 0 := rfl

end KWDensity057

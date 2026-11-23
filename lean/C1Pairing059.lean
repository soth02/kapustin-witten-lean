/-
Packet 059 -- C1 PAIRING normalization (right-hand side, part 2).

Separately compiled piece of the unchanged first-block (C1) density identity.
`pairingPoly059` is an EXPLICIT polynomial in h, s and the literal original profile
slots, generated from the ACCEPTED057 row formulas by
`computation/slotpoly059.py` (exact Fraction arithmetic, no sympy/numpy).  The
generated text is not evidence: the bridge below is checked by the pinned Lean
binary against the accepted rows, and this file compiles on its own.

Route: transport `D = h ^ 2 * s ^ 2` through the ORIGINAL expression by `ring`
(no `field_simp`, no invertibility assumed), then rewrite every action atom with
the accepted058 scaled row twins, then the literal C1 mask rows, then `ring`.
-/
import ScaledSides058

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace KWDensity059

open KWDensity055 KWDensity056 KWDensity057 KWDensity058

noncomputable def pairingPoly059 (h s : ℝ) (u v ud vd : Fin 24 → ℝ) : ℝ :=
  ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 0 * ud 0 + ((-2 : ℝ) * h * s ^ 3 + (2 : ℝ) * h ^ 3 * s ^ 3) * u 0 * ud 4 + ((-2 : ℝ) * h * s ^ 3 + (2 : ℝ) * h ^ 3 * s ^ 3) * u 0 * ud 8 + ((-2 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4 * s ^ 2) * u 0 * ud 10 + ((2 : ℝ) * h ^ 2 * s ^ 2 + (-2 : ℝ) * h ^ 4 * s ^ 2) * u 0 * ud 14 + (h ^ 2 * s ^ 3) * u 0 * ud 18 + ((-2 : ℝ) * h ^ 2 * s ^ 3) * u 0 * vd 15 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 0 * vd 21 + ((-2 : ℝ) * h * s ^ 3 + (2 : ℝ) * h ^ 3 * s ^ 3) * u 4 * ud 0 + ((-2 : ℝ) * h * s ^ 2 + (-2 : ℝ) * h ^ 3 * s ^ 2 + (4 : ℝ) * h ^ 5 * s ^ 2) * u 4 * ud 8 + ((-1 : ℝ) * h ^ 2 * s ^ 3) * u 4 * ud 10 + ((4 : ℝ) * h ^ 4 * s ^ 3) * u 4 * ud 14 + ((-2 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4 * s ^ 2) * u 4 * ud 18 + ((2 : ℝ) * h ^ 3 * s ^ 2) * u 4 * vd 7 + ((2 : ℝ) * h ^ 2 * s ^ 3) * u 4 * vd 13 + ((-2 : ℝ) * h * s ^ 3 + (2 : ℝ) * h ^ 3 * s ^ 3) * u 8 * ud 0 + ((-2 : ℝ) * h * s ^ 2 + (-2 : ℝ) * h ^ 3 * s ^ 2 + (4 : ℝ) * h ^ 5 * s ^ 2) * u 8 * ud 4 + ((-4 : ℝ) * h ^ 4 * s ^ 3) * u 8 * ud 10 + (h ^ 2 * s ^ 3) * u 8 * ud 14 + ((-2 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4 * s ^ 2) * u 8 * ud 18 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 8 * vd 5 + ((2 : ℝ) * h ^ 2 * s ^ 3) * u 8 * vd 11 + ((-2 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4 * s ^ 2) * u 10 * ud 0 + ((-1 : ℝ) * h ^ 2 * s ^ 3) * u 10 * ud 4 + ((-4 : ℝ) * h ^ 4 * s ^ 3) * u 10 * ud 8 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 10 * ud 10 + ((-2 : ℝ) * h * s ^ 2 + (-2 : ℝ) * h ^ 3 * s ^ 2 + (4 : ℝ) * h ^ 5 * s ^ 2) * u 10 * ud 14 + ((2 : ℝ) * h * s ^ 3 + (-2 : ℝ) * h ^ 3 * s ^ 3) * u 10 * ud 18 + ((-2 : ℝ) * h ^ 2 * s ^ 3) * u 10 * vd 7 + ((2 : ℝ) * h ^ 3 * s ^ 2) * u 10 * vd 13 + ((2 : ℝ) * h ^ 2 * s ^ 2 + (-2 : ℝ) * h ^ 4 * s ^ 2) * u 14 * ud 0 + ((4 : ℝ) * h ^ 4 * s ^ 3) * u 14 * ud 4 + (h ^ 2 * s ^ 3) * u 14 * ud 8 + ((-2 : ℝ) * h * s ^ 2 + (-2 : ℝ) * h ^ 3 * s ^ 2 + (4 : ℝ) * h ^ 5 * s ^ 2) * u 14 * ud 10 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 14 * ud 14 + ((-2 : ℝ) * h * s ^ 3 + (2 : ℝ) * h ^ 3 * s ^ 3) * u 14 * ud 18 + ((-2 : ℝ) * h ^ 2 * s ^ 3) * u 14 * vd 5 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 14 * vd 11 + (h ^ 2 * s ^ 3) * u 18 * ud 0 + ((-2 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4 * s ^ 2) * u 18 * ud 4 + ((-2 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4 * s ^ 2) * u 18 * ud 8 + ((2 : ℝ) * h * s ^ 3 + (-2 : ℝ) * h ^ 3 * s ^ 3) * u 18 * ud 10 + ((-2 : ℝ) * h * s ^ 3 + (2 : ℝ) * h ^ 3 * s ^ 3) * u 18 * ud 14 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 18 * vd 15 + ((2 : ℝ) * h ^ 2 * s ^ 3) * u 18 * vd 21 + ((-2 : ℝ) * h ^ 2 * s ^ 3) * ud 0 * v 15 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * ud 0 * v 21 + ((2 : ℝ) * h ^ 3 * s ^ 2) * ud 4 * v 7 + ((2 : ℝ) * h ^ 2 * s ^ 3) * ud 4 * v 13 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * ud 8 * v 5 + ((2 : ℝ) * h ^ 2 * s ^ 3) * ud 8 * v 11 + ((-2 : ℝ) * h ^ 2 * s ^ 3) * ud 10 * v 7 + ((2 : ℝ) * h ^ 3 * s ^ 2) * ud 10 * v 13 + ((-2 : ℝ) * h ^ 2 * s ^ 3) * ud 14 * v 5 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * ud 14 * v 11 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * ud 18 * v 15 + ((2 : ℝ) * h ^ 2 * s ^ 3) * ud 18 * v 21 + ((2 : ℝ) * h * s ^ 2 + (2 : ℝ) * h ^ 3 * s ^ 2 + (-4 : ℝ) * h ^ 5 * s ^ 2) * v 5 * vd 7 + ((-1 : ℝ) * h ^ 2 * s ^ 3) * v 5 * vd 11 + ((-4 : ℝ) * h ^ 4 * s ^ 3) * v 5 * vd 13 + ((2 : ℝ) * h ^ 2 * s ^ 2 + (-2 : ℝ) * h ^ 4 * s ^ 2) * v 5 * vd 15 + ((-2 : ℝ) * h * s ^ 3 + (2 : ℝ) * h ^ 3 * s ^ 3) * v 5 * vd 21 + ((2 : ℝ) * h * s ^ 2 + (2 : ℝ) * h ^ 3 * s ^ 2 + (-4 : ℝ) * h ^ 5 * s ^ 2) * v 7 * vd 5 + ((4 : ℝ) * h ^ 4 * s ^ 3) * v 7 * vd 11 + (h ^ 2 * s ^ 3) * v 7 * vd 13 + ((-2 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4 * s ^ 2) * v 7 * vd 15 + ((2 : ℝ) * h * s ^ 3 + (-2 : ℝ) * h ^ 3 * s ^ 3) * v 7 * vd 21 + ((-1 : ℝ) * h ^ 2 * s ^ 3) * v 11 * vd 5 + ((4 : ℝ) * h ^ 4 * s ^ 3) * v 11 * vd 7 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * v 11 * vd 11 + ((2 : ℝ) * h * s ^ 2 + (2 : ℝ) * h ^ 3 * s ^ 2 + (-4 : ℝ) * h ^ 5 * s ^ 2) * v 11 * vd 13 + ((-2 : ℝ) * h * s ^ 3 + (2 : ℝ) * h ^ 3 * s ^ 3) * v 11 * vd 15 + ((-2 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4 * s ^ 2) * v 11 * vd 21 + ((-4 : ℝ) * h ^ 4 * s ^ 3) * v 13 * vd 5 + (h ^ 2 * s ^ 3) * v 13 * vd 7 + ((2 : ℝ) * h * s ^ 2 + (2 : ℝ) * h ^ 3 * s ^ 2 + (-4 : ℝ) * h ^ 5 * s ^ 2) * v 13 * vd 11 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * v 13 * vd 13 + ((-2 : ℝ) * h * s ^ 3 + (2 : ℝ) * h ^ 3 * s ^ 3) * v 13 * vd 15 + ((-2 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4 * s ^ 2) * v 13 * vd 21 + ((2 : ℝ) * h ^ 2 * s ^ 2 + (-2 : ℝ) * h ^ 4 * s ^ 2) * v 15 * vd 5 + ((-2 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4 * s ^ 2) * v 15 * vd 7 + ((-2 : ℝ) * h * s ^ 3 + (2 : ℝ) * h ^ 3 * s ^ 3) * v 15 * vd 11 + ((-2 : ℝ) * h * s ^ 3 + (2 : ℝ) * h ^ 3 * s ^ 3) * v 15 * vd 13 + ((-1 : ℝ) * h ^ 2 * s ^ 3) * v 15 * vd 21 + ((-2 : ℝ) * h * s ^ 3 + (2 : ℝ) * h ^ 3 * s ^ 3) * v 21 * vd 5 + ((2 : ℝ) * h * s ^ 3 + (-2 : ℝ) * h ^ 3 * s ^ 3) * v 21 * vd 7 + ((-2 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4 * s ^ 2) * v 21 * vd 11 + ((-2 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4 * s ^ 2) * v 21 * vd 13 + ((-1 : ℝ) * h ^ 2 * s ^ 3) * v 21 * vd 15 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * v 21 * vd 21

/-- Transport of the lane multiplier through the original pairing group. -/
theorem pairingScaled059 (h s : ℝ) (u v ud vd : Fin 24 → ℝ) :
    h ^ 2 * s ^ 2 * (2 * pair055 (cat055 (maskU1056 ud) (maskV1056 vd))
        (T1055 h s (cat055 (maskU1056 u) (maskV1056 v))))
      = 2 * (wC1057 ud vd 0 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 0) + wC1057 ud vd 1 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 1) + wC1057 ud vd 2 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 2) + wC1057 ud vd 3 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 3) + wC1057 ud vd 4 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 4) + wC1057 ud vd 5 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 5) + wC1057 ud vd 6 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 6) + wC1057 ud vd 7 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 7) + wC1057 ud vd 8 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 8) + wC1057 ud vd 9 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 9) + wC1057 ud vd 10 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 10) + wC1057 ud vd 11 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 11) + wC1057 ud vd 12 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 12) + wC1057 ud vd 13 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 13) + wC1057 ud vd 14 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 14) + wC1057 ud vd 15 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 15) + wC1057 ud vd 16 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 16) + wC1057 ud vd 17 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 17) + wC1057 ud vd 18 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 18) + wC1057 ud vd 19 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 19) + wC1057 ud vd 20 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 20) + wC1057 ud vd 21 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 21) + wC1057 ud vd 22 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 22) + wC1057 ud vd 23 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 23) + wC1057 ud vd 24 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 24) + wC1057 ud vd 25 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 25) + wC1057 ud vd 26 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 26) + wC1057 ud vd 27 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 27) + wC1057 ud vd 28 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 28) + wC1057 ud vd 29 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 29) + wC1057 ud vd 30 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 30) + wC1057 ud vd 31 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 31) + wC1057 ud vd 32 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 32) + wC1057 ud vd 33 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 33) + wC1057 ud vd 34 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 34) + wC1057 ud vd 35 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 35) + wC1057 ud vd 36 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 36) + wC1057 ud vd 37 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 37) + wC1057 ud vd 38 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 38) + wC1057 ud vd 39 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 39) + wC1057 ud vd 40 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 40) + wC1057 ud vd 41 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 41) + wC1057 ud vd 42 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 42) + wC1057 ud vd 43 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 43) + wC1057 ud vd 44 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 44) + wC1057 ud vd 45 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 45) + wC1057 ud vd 46 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 46) + wC1057 ud vd 47 * (h ^ 2 * s ^ 2 * T1055 h s (wC1057 u v) 47)) := by
  rw [cat_mask_wC1057 u v, cat_mask_wC1057 ud vd]
  simp only [pair055, sum_univ_48_057]
  ring

/-- Normalization 4 of 4: `D` times the original pairing group equals the
explicit polynomial `pairingPoly059`. -/
theorem c1Pairing059 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (u v ud vd : Fin 24 → ℝ) :
    h ^ 2 * s ^ 2 * (2 * pair055 (cat055 (maskU1056 ud) (maskV1056 vd))
        (T1055 h s (cat055 (maskU1056 u) (maskV1056 v))))
      = pairingPoly059 h s u v ud vd := by
  rw [pairingScaled059 h s u v ud vd]
  simp only [tS058_0 h s hh0 hs0 (wC1057 u v),
    tS058_1 h s hh0 hs0 (wC1057 u v),
    tS058_2 h s hh0 hs0 (wC1057 u v),
    tS058_3 h s hh0 hs0 (wC1057 u v),
    tS058_4 h s hh0 hs0 (wC1057 u v),
    tS058_5 h s hh0 hs0 (wC1057 u v),
    tS058_6 h s hh0 hs0 (wC1057 u v),
    tS058_7 h s hh0 hs0 (wC1057 u v),
    tS058_8 h s hh0 hs0 (wC1057 u v),
    tS058_9 h s hh0 hs0 (wC1057 u v),
    tS058_10 h s hh0 hs0 (wC1057 u v),
    tS058_11 h s hh0 hs0 (wC1057 u v),
    tS058_12 h s hh0 hs0 (wC1057 u v),
    tS058_13 h s hh0 hs0 (wC1057 u v),
    tS058_14 h s hh0 hs0 (wC1057 u v),
    tS058_15 h s hh0 hs0 (wC1057 u v),
    tS058_16 h s hh0 hs0 (wC1057 u v),
    tS058_17 h s hh0 hs0 (wC1057 u v),
    tS058_18 h s hh0 hs0 (wC1057 u v),
    tS058_19 h s hh0 hs0 (wC1057 u v),
    tS058_20 h s hh0 hs0 (wC1057 u v),
    tS058_21 h s hh0 hs0 (wC1057 u v),
    tS058_22 h s hh0 hs0 (wC1057 u v),
    tS058_23 h s hh0 hs0 (wC1057 u v),
    tS058_24 h s hh0 hs0 (wC1057 u v),
    tS058_25 h s hh0 hs0 (wC1057 u v),
    tS058_26 h s hh0 hs0 (wC1057 u v),
    tS058_27 h s hh0 hs0 (wC1057 u v),
    tS058_28 h s hh0 hs0 (wC1057 u v),
    tS058_29 h s hh0 hs0 (wC1057 u v),
    tS058_30 h s hh0 hs0 (wC1057 u v),
    tS058_31 h s hh0 hs0 (wC1057 u v),
    tS058_32 h s hh0 hs0 (wC1057 u v),
    tS058_33 h s hh0 hs0 (wC1057 u v),
    tS058_34 h s hh0 hs0 (wC1057 u v),
    tS058_35 h s hh0 hs0 (wC1057 u v),
    tS058_36 h s hh0 hs0 (wC1057 u v),
    tS058_37 h s hh0 hs0 (wC1057 u v),
    tS058_38 h s hh0 hs0 (wC1057 u v),
    tS058_39 h s hh0 hs0 (wC1057 u v),
    tS058_40 h s hh0 hs0 (wC1057 u v),
    tS058_41 h s hh0 hs0 (wC1057 u v),
    tS058_42 h s hh0 hs0 (wC1057 u v),
    tS058_43 h s hh0 hs0 (wC1057 u v),
    tS058_44 h s hh0 hs0 (wC1057 u v),
    tS058_45 h s hh0 hs0 (wC1057 u v),
    tS058_46 h s hh0 hs0 (wC1057 u v),
    tS058_47 h s hh0 hs0 (wC1057 u v)]
  simp only [wc1_row057_0, wc1_row057_1, wc1_row057_2, wc1_row057_3, wc1_row057_4, wc1_row057_5, wc1_row057_6, wc1_row057_7, wc1_row057_8, wc1_row057_9, wc1_row057_10, wc1_row057_11, wc1_row057_12, wc1_row057_13, wc1_row057_14, wc1_row057_15, wc1_row057_16, wc1_row057_17, wc1_row057_18, wc1_row057_19, wc1_row057_20, wc1_row057_21, wc1_row057_22, wc1_row057_23, wc1_row057_24, wc1_row057_25, wc1_row057_26, wc1_row057_27, wc1_row057_28, wc1_row057_29, wc1_row057_30, wc1_row057_31, wc1_row057_32, wc1_row057_33, wc1_row057_34, wc1_row057_35, wc1_row057_36, wc1_row057_37, wc1_row057_38, wc1_row057_39, wc1_row057_40, wc1_row057_41, wc1_row057_42, wc1_row057_43, wc1_row057_44, wc1_row057_45, wc1_row057_46, wc1_row057_47]
  simp only [pairingPoly059]
  ring

end KWDensity059

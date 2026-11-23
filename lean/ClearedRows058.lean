/-
Packet 058 -- CONTROLLED DENOMINATOR lane.

Every lemma here is the ACCEPTED057 row equation (`Rows057`, pinned sha256
ac7639628b3c909820f81a2d1f2fb1b4de467ab78928a8c910cf961a44252390) multiplied by
the smallest monomial in `h`, `s` that makes it polynomial.  The multipliers are
not guessed: `computation/cleared_rows058.py` parses every accepted row into an
exact Fraction-coefficient polynomial and reports the minimum exponent per
family (`build/denominator-census058.json`):

    a  h^0 s^0 | gamma h^0 s^0 | cphi h^0 s^1 | d h^1 s^1
    t1 h^1 s^0 | td1   h^2 s^1 | v1   h^2 s^2

so `D = h ^ 2 * s ^ 2` clears EVERY family, and `aVec`/`bVec` (= A + D -+ Cphi)
are cleared by `h * s` alone.  The density is quadratic in `aVec`/`bVec`, so ONE
power of `D` clears the whole identity -- this is the measured replacement for
packet 057's global `field_simp`, which cross-multiplied to `h ^ 37 * s ^ 37`
(`work/auto-kw-angular-057/build/parent/ComponentOne057.log`).
-/
import Rows057
import ProjectorData054

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWDensity058

open KWDensity055 KWDensity056 KWDensity057

/-! ### The lane multiplier is nonzero on the unchanged interior assumptions -/

theorem D058_ne_zero (h s : ℝ) (hh : 0 < h) (hs : 0 < s) : h ^ 2 * s ^ 2 ≠ 0 := by
  have : (0 : ℝ) < h ^ 2 * s ^ 2 := by positivity
  exact ne_of_gt this

/-! ### Scaled twins of the accepted `aVec` / `bVec` rows (multiplier `h * s`) -/

theorem aS058_0 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 0) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 3 + (h * s + (-1 : ℝ) * h ^ 3 * s) * z 9 + (s ^ 2) * x 17 + ((-1 : ℝ) * s ^ 2) * x 19 + ((-1 : ℝ) * h) * y 6 := by
  simp only [aVec055]
  rw [a_row057_0, d_row057_0, cphi_row057_0]
  field_simp
  ring

theorem bS058_0 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 0) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 3 + (h * s + (-1 : ℝ) * h ^ 3 * s) * z 9 + (s ^ 2) * y 17 + ((-1 : ℝ) * s ^ 2) * y 19 + (h) * x 6 := by
  simp only [bVec055]
  rw [a_row057_0, d_row057_0, cphi_row057_0]
  field_simp
  ring

theorem aS058_1 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 1) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 4 + (h * s + (-1 : ℝ) * h ^ 3 * s) * z 10 + (h * s ^ 2) * x 8 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * x 14 + (s ^ 2) * x 18 + ((-1 : ℝ) * h) * y 7 := by
  simp only [aVec055]
  rw [a_row057_1, d_row057_1, cphi_row057_1]
  field_simp
  ring

theorem bS058_1 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 1) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 4 + (h * s + (-1 : ℝ) * h ^ 3 * s) * z 10 + (h * s ^ 2) * y 8 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * y 14 + (s ^ 2) * y 18 + (h) * x 7 := by
  simp only [bVec055]
  rw [a_row057_1, d_row057_1, cphi_row057_1]
  field_simp
  ring

theorem aS058_2 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 2) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 5 + (h * s + (-1 : ℝ) * h ^ 3 * s) * z 11 + ((-1 : ℝ) * h * s ^ 2) * x 7 + (s + h ^ 2 * s) * x 13 + ((-1 : ℝ) * s ^ 2) * x 15 + ((-1 : ℝ) * h) * y 8 := by
  simp only [aVec055]
  rw [a_row057_2, d_row057_2, cphi_row057_2]
  field_simp
  ring

theorem bS058_2 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 2) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 5 + (h * s + (-1 : ℝ) * h ^ 3 * s) * z 11 + ((-1 : ℝ) * h * s ^ 2) * y 7 + (s + h ^ 2 * s) * y 13 + ((-1 : ℝ) * s ^ 2) * y 15 + (h) * x 8 := by
  simp only [bVec055]
  rw [a_row057_2, d_row057_2, cphi_row057_2]
  field_simp
  ring

theorem aS058_3 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 3) = (h ^ 2 * s ^ 2) * z 0 + ((-1 : ℝ) * h * s + h ^ 3 * s) * z 18 + ((-1 : ℝ) * h) * x 0 + ((-1 : ℝ) * s ^ 2) * x 10 + (s ^ 2) * x 14 + ((-1 : ℝ) * h) * y 21 := by
  simp only [aVec055]
  rw [a_row057_3, d_row057_3, cphi_row057_3]
  field_simp
  ring

theorem bS058_3 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 3) = (h ^ 2 * s ^ 2) * z 0 + ((-1 : ℝ) * h * s + h ^ 3 * s) * z 18 + ((-1 : ℝ) * h) * y 0 + ((-1 : ℝ) * s ^ 2) * y 10 + (s ^ 2) * y 14 + (h) * x 21 := by
  simp only [bVec055]
  rw [a_row057_3, d_row057_3, cphi_row057_3]
  field_simp
  ring

theorem aS058_4 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 4) = (h ^ 2 * s ^ 2) * z 1 + ((-1 : ℝ) * h * s + h ^ 3 * s) * z 19 + ((-1 : ℝ) * h) * x 1 + (s ^ 2) * x 9 + (s + h ^ 2 * s) * x 17 + (h * s ^ 2) * x 23 + ((-1 : ℝ) * h) * y 22 := by
  simp only [aVec055]
  rw [a_row057_4, d_row057_4, cphi_row057_4]
  field_simp
  ring

theorem bS058_4 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 4) = (h ^ 2 * s ^ 2) * z 1 + ((-1 : ℝ) * h * s + h ^ 3 * s) * z 19 + ((-1 : ℝ) * h) * y 1 + (s ^ 2) * y 9 + (s + h ^ 2 * s) * y 17 + (h * s ^ 2) * y 23 + (h) * x 22 := by
  simp only [bVec055]
  rw [a_row057_4, d_row057_4, cphi_row057_4]
  field_simp
  ring

theorem aS058_5 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 5) = (h ^ 2 * s ^ 2) * z 2 + ((-1 : ℝ) * h * s + h ^ 3 * s) * z 20 + ((-1 : ℝ) * h) * x 2 + ((-1 : ℝ) * s ^ 2) * x 12 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * x 16 + ((-1 : ℝ) * h * s ^ 2) * x 22 + ((-1 : ℝ) * h) * y 23 := by
  simp only [aVec055]
  rw [a_row057_5, d_row057_5, cphi_row057_5]
  field_simp
  ring

theorem bS058_5 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 5) = (h ^ 2 * s ^ 2) * z 2 + ((-1 : ℝ) * h * s + h ^ 3 * s) * z 20 + ((-1 : ℝ) * h) * y 2 + ((-1 : ℝ) * s ^ 2) * y 12 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * y 16 + ((-1 : ℝ) * h * s ^ 2) * y 22 + (h) * x 23 := by
  simp only [bVec055]
  rw [a_row057_5, d_row057_5, cphi_row057_5]
  field_simp
  ring

theorem aS058_6 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 6) = (h * s + (-1 : ℝ) * h ^ 3 * s) * z 15 + (h ^ 2 * s ^ 2) * z 21 + ((-1 : ℝ) * s ^ 2) * x 11 + ((-1 : ℝ) * s ^ 2) * x 13 + ((-1 : ℝ) * h) * x 21 + (h) * y 0 := by
  simp only [aVec055]
  rw [a_row057_6, d_row057_6, cphi_row057_6]
  field_simp
  ring

theorem bS058_6 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 6) = (h * s + (-1 : ℝ) * h ^ 3 * s) * z 15 + (h ^ 2 * s ^ 2) * z 21 + ((-1 : ℝ) * s ^ 2) * y 11 + ((-1 : ℝ) * s ^ 2) * y 13 + ((-1 : ℝ) * h) * y 21 + ((-1 : ℝ) * h) * x 0 := by
  simp only [bVec055]
  rw [a_row057_6, d_row057_6, cphi_row057_6]
  field_simp
  ring

theorem aS058_7 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 7) = (h * s + (-1 : ℝ) * h ^ 3 * s) * z 16 + (h ^ 2 * s ^ 2) * z 22 + ((-1 : ℝ) * h * s ^ 2) * x 2 + (s ^ 2) * x 12 + (s + h ^ 2 * s) * x 20 + ((-1 : ℝ) * h) * x 22 + (h) * y 1 := by
  simp only [aVec055]
  rw [a_row057_7, d_row057_7, cphi_row057_7]
  field_simp
  ring

theorem bS058_7 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 7) = (h * s + (-1 : ℝ) * h ^ 3 * s) * z 16 + (h ^ 2 * s ^ 2) * z 22 + ((-1 : ℝ) * h * s ^ 2) * y 2 + (s ^ 2) * y 12 + (s + h ^ 2 * s) * y 20 + ((-1 : ℝ) * h) * y 22 + ((-1 : ℝ) * h) * x 1 := by
  simp only [bVec055]
  rw [a_row057_7, d_row057_7, cphi_row057_7]
  field_simp
  ring

theorem aS058_8 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 8) = (h * s + (-1 : ℝ) * h ^ 3 * s) * z 17 + (h ^ 2 * s ^ 2) * z 23 + (h * s ^ 2) * x 1 + (s ^ 2) * x 9 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * x 19 + ((-1 : ℝ) * h) * x 23 + (h) * y 2 := by
  simp only [aVec055]
  rw [a_row057_8, d_row057_8, cphi_row057_8]
  field_simp
  ring

theorem bS058_8 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 8) = (h * s + (-1 : ℝ) * h ^ 3 * s) * z 17 + (h ^ 2 * s ^ 2) * z 23 + (h * s ^ 2) * y 1 + (s ^ 2) * y 9 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * y 19 + ((-1 : ℝ) * h) * y 23 + ((-1 : ℝ) * h) * x 2 := by
  simp only [bVec055]
  rw [a_row057_8, d_row057_8, cphi_row057_8]
  field_simp
  ring

theorem aS058_9 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 9) = ((-1 : ℝ) * h * s + h ^ 3 * s) * z 0 + ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 18 + (s ^ 2) * x 4 + (s ^ 2) * x 8 + (h) * y 15 := by
  simp only [aVec055]
  rw [a_row057_9, d_row057_9, cphi_row057_9]
  field_simp
  ring

theorem bS058_9 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 9) = ((-1 : ℝ) * h * s + h ^ 3 * s) * z 0 + ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 18 + (s ^ 2) * y 4 + (s ^ 2) * y 8 + ((-1 : ℝ) * h) * x 15 := by
  simp only [bVec055]
  rw [a_row057_9, d_row057_9, cphi_row057_9]
  field_simp
  ring

theorem aS058_10 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 10) = ((-1 : ℝ) * h * s + h ^ 3 * s) * z 1 + ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 19 + ((-1 : ℝ) * s ^ 2) * x 3 + ((-1 : ℝ) * h * s ^ 2) * x 17 + (s + h ^ 2 * s) * x 23 + (h) * y 16 := by
  simp only [aVec055]
  rw [a_row057_10, d_row057_10, cphi_row057_10]
  field_simp
  ring

theorem bS058_10 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 10) = ((-1 : ℝ) * h * s + h ^ 3 * s) * z 1 + ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 19 + ((-1 : ℝ) * s ^ 2) * y 3 + ((-1 : ℝ) * h * s ^ 2) * y 17 + (s + h ^ 2 * s) * y 23 + ((-1 : ℝ) * h) * x 16 := by
  simp only [bVec055]
  rw [a_row057_10, d_row057_10, cphi_row057_10]
  field_simp
  ring

theorem aS058_11 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 11) = ((-1 : ℝ) * h * s + h ^ 3 * s) * z 2 + ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 20 + ((-1 : ℝ) * s ^ 2) * x 6 + (h * s ^ 2) * x 16 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * x 22 + (h) * y 17 := by
  simp only [aVec055]
  rw [a_row057_11, d_row057_11, cphi_row057_11]
  field_simp
  ring

theorem bS058_11 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 11) = ((-1 : ℝ) * h * s + h ^ 3 * s) * z 2 + ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 20 + ((-1 : ℝ) * s ^ 2) * y 6 + (h * s ^ 2) * y 16 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * y 22 + ((-1 : ℝ) * h) * x 17 := by
  simp only [bVec055]
  rw [a_row057_11, d_row057_11, cphi_row057_11]
  field_simp
  ring

theorem aS058_12 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 12) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 15 + (h * s + (-1 : ℝ) * h ^ 3 * s) * z 21 + ((-1 : ℝ) * s ^ 2) * x 5 + (s ^ 2) * x 7 + ((-1 : ℝ) * h) * y 18 := by
  simp only [aVec055]
  rw [a_row057_12, d_row057_12, cphi_row057_12]
  field_simp
  ring

theorem bS058_12 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 12) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 15 + (h * s + (-1 : ℝ) * h ^ 3 * s) * z 21 + ((-1 : ℝ) * s ^ 2) * y 5 + (s ^ 2) * y 7 + (h) * x 18 := by
  simp only [bVec055]
  rw [a_row057_12, d_row057_12, cphi_row057_12]
  field_simp
  ring

theorem aS058_13 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 13) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 16 + (h * s + (-1 : ℝ) * h ^ 3 * s) * z 22 + (s + h ^ 2 * s) * x 2 + ((-1 : ℝ) * s ^ 2) * x 6 + (h * s ^ 2) * x 20 + ((-1 : ℝ) * h) * y 19 := by
  simp only [aVec055]
  rw [a_row057_13, d_row057_13, cphi_row057_13]
  field_simp
  ring

theorem bS058_13 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 13) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 16 + (h * s + (-1 : ℝ) * h ^ 3 * s) * z 22 + (s + h ^ 2 * s) * y 2 + ((-1 : ℝ) * s ^ 2) * y 6 + (h * s ^ 2) * y 20 + (h) * x 19 := by
  simp only [bVec055]
  rw [a_row057_13, d_row057_13, cphi_row057_13]
  field_simp
  ring

theorem aS058_14 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 14) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 17 + (h * s + (-1 : ℝ) * h ^ 3 * s) * z 23 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * x 1 + (s ^ 2) * x 3 + ((-1 : ℝ) * h * s ^ 2) * x 19 + ((-1 : ℝ) * h) * y 20 := by
  simp only [aVec055]
  rw [a_row057_14, d_row057_14, cphi_row057_14]
  field_simp
  ring

theorem bS058_14 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 14) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 17 + (h * s + (-1 : ℝ) * h ^ 3 * s) * z 23 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * y 1 + (s ^ 2) * y 3 + ((-1 : ℝ) * h * s ^ 2) * y 19 + (h) * x 20 := by
  simp only [bVec055]
  rw [a_row057_14, d_row057_14, cphi_row057_14]
  field_simp
  ring

theorem aS058_15 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 15) = ((-1 : ℝ) * h * s + h ^ 3 * s) * z 6 + (h ^ 2 * s ^ 2) * z 12 + ((-1 : ℝ) * s ^ 2) * x 2 + ((-1 : ℝ) * h) * x 12 + (s ^ 2) * x 22 + ((-1 : ℝ) * h) * y 9 := by
  simp only [aVec055]
  rw [a_row057_15, d_row057_15, cphi_row057_15]
  field_simp
  ring

theorem bS058_15 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 15) = ((-1 : ℝ) * h * s + h ^ 3 * s) * z 6 + (h ^ 2 * s ^ 2) * z 12 + ((-1 : ℝ) * s ^ 2) * y 2 + ((-1 : ℝ) * h) * y 12 + (s ^ 2) * y 22 + (h) * x 9 := by
  simp only [bVec055]
  rw [a_row057_15, d_row057_15, cphi_row057_15]
  field_simp
  ring

theorem aS058_16 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 16) = ((-1 : ℝ) * h * s + h ^ 3 * s) * z 7 + (h ^ 2 * s ^ 2) * z 13 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * x 5 + (h * s ^ 2) * x 11 + ((-1 : ℝ) * h) * x 13 + ((-1 : ℝ) * s ^ 2) * x 21 + ((-1 : ℝ) * h) * y 10 := by
  simp only [aVec055]
  rw [a_row057_16, d_row057_16, cphi_row057_16]
  field_simp
  ring

theorem bS058_16 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 16) = ((-1 : ℝ) * h * s + h ^ 3 * s) * z 7 + (h ^ 2 * s ^ 2) * z 13 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * y 5 + (h * s ^ 2) * y 11 + ((-1 : ℝ) * h) * y 13 + ((-1 : ℝ) * s ^ 2) * y 21 + (h) * x 10 := by
  simp only [bVec055]
  rw [a_row057_16, d_row057_16, cphi_row057_16]
  field_simp
  ring

theorem aS058_17 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 17) = ((-1 : ℝ) * h * s + h ^ 3 * s) * z 8 + (h ^ 2 * s ^ 2) * z 14 + (s ^ 2) * x 0 + (s + h ^ 2 * s) * x 4 + ((-1 : ℝ) * h * s ^ 2) * x 10 + ((-1 : ℝ) * h) * x 14 + ((-1 : ℝ) * h) * y 11 := by
  simp only [aVec055]
  rw [a_row057_17, d_row057_17, cphi_row057_17]
  field_simp
  ring

theorem bS058_17 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 17) = ((-1 : ℝ) * h * s + h ^ 3 * s) * z 8 + (h ^ 2 * s ^ 2) * z 14 + (s ^ 2) * y 0 + (s + h ^ 2 * s) * y 4 + ((-1 : ℝ) * h * s ^ 2) * y 10 + ((-1 : ℝ) * h) * y 14 + (h) * x 11 := by
  simp only [bVec055]
  rw [a_row057_17, d_row057_17, cphi_row057_17]
  field_simp
  ring

theorem aS058_18 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 18) = (h * s + (-1 : ℝ) * h ^ 3 * s) * z 3 + (h ^ 2 * s ^ 2) * z 9 + (s ^ 2) * x 1 + ((-1 : ℝ) * h) * x 9 + (s ^ 2) * x 23 + (h) * y 12 := by
  simp only [aVec055]
  rw [a_row057_18, d_row057_18, cphi_row057_18]
  field_simp
  ring

theorem bS058_18 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 18) = (h * s + (-1 : ℝ) * h ^ 3 * s) * z 3 + (h ^ 2 * s ^ 2) * z 9 + (s ^ 2) * y 1 + ((-1 : ℝ) * h) * y 9 + (s ^ 2) * y 23 + ((-1 : ℝ) * h) * x 12 := by
  simp only [bVec055]
  rw [a_row057_18, d_row057_18, cphi_row057_18]
  field_simp
  ring

theorem aS058_19 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 19) = (h * s + (-1 : ℝ) * h ^ 3 * s) * z 4 + (h ^ 2 * s ^ 2) * z 10 + ((-1 : ℝ) * s ^ 2) * x 0 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * x 8 + ((-1 : ℝ) * h) * x 10 + ((-1 : ℝ) * h * s ^ 2) * x 14 + (h) * y 13 := by
  simp only [aVec055]
  rw [a_row057_19, d_row057_19, cphi_row057_19]
  field_simp
  ring

theorem bS058_19 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 19) = (h * s + (-1 : ℝ) * h ^ 3 * s) * z 4 + (h ^ 2 * s ^ 2) * z 10 + ((-1 : ℝ) * s ^ 2) * y 0 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * y 8 + ((-1 : ℝ) * h) * y 10 + ((-1 : ℝ) * h * s ^ 2) * y 14 + ((-1 : ℝ) * h) * x 13 := by
  simp only [bVec055]
  rw [a_row057_19, d_row057_19, cphi_row057_19]
  field_simp
  ring

theorem aS058_20 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 20) = (h * s + (-1 : ℝ) * h ^ 3 * s) * z 5 + (h ^ 2 * s ^ 2) * z 11 + (s + h ^ 2 * s) * x 7 + ((-1 : ℝ) * h) * x 11 + (h * s ^ 2) * x 13 + ((-1 : ℝ) * s ^ 2) * x 21 + (h) * y 14 := by
  simp only [aVec055]
  rw [a_row057_20, d_row057_20, cphi_row057_20]
  field_simp
  ring

theorem bS058_20 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 20) = (h * s + (-1 : ℝ) * h ^ 3 * s) * z 5 + (h ^ 2 * s ^ 2) * z 11 + (s + h ^ 2 * s) * y 7 + ((-1 : ℝ) * h) * y 11 + (h * s ^ 2) * y 13 + ((-1 : ℝ) * s ^ 2) * y 21 + ((-1 : ℝ) * h) * x 14 := by
  simp only [bVec055]
  rw [a_row057_20, d_row057_20, cphi_row057_20]
  field_simp
  ring

theorem aS058_21 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 21) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 6 + ((-1 : ℝ) * h * s + h ^ 3 * s) * z 12 + ((-1 : ℝ) * s ^ 2) * x 16 + ((-1 : ℝ) * s ^ 2) * x 20 + (h) * y 3 := by
  simp only [aVec055]
  rw [a_row057_21, d_row057_21, cphi_row057_21]
  field_simp
  ring

theorem bS058_21 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 21) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 6 + ((-1 : ℝ) * h * s + h ^ 3 * s) * z 12 + ((-1 : ℝ) * s ^ 2) * y 16 + ((-1 : ℝ) * s ^ 2) * y 20 + ((-1 : ℝ) * h) * x 3 := by
  simp only [bVec055]
  rw [a_row057_21, d_row057_21, cphi_row057_21]
  field_simp
  ring

theorem aS058_22 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 22) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 7 + ((-1 : ℝ) * h * s + h ^ 3 * s) * z 13 + ((-1 : ℝ) * h * s ^ 2) * x 5 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * x 11 + (s ^ 2) * x 15 + (h) * y 4 := by
  simp only [aVec055]
  rw [a_row057_22, d_row057_22, cphi_row057_22]
  field_simp
  ring

theorem bS058_22 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 22) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 7 + ((-1 : ℝ) * h * s + h ^ 3 * s) * z 13 + ((-1 : ℝ) * h * s ^ 2) * y 5 + ((-1 : ℝ) * s + (-1 : ℝ) * h ^ 2 * s) * y 11 + (s ^ 2) * y 15 + ((-1 : ℝ) * h) * x 4 := by
  simp only [bVec055]
  rw [a_row057_22, d_row057_22, cphi_row057_22]
  field_simp
  ring

theorem aS058_23 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (aVec055 h s x y z 23) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 8 + ((-1 : ℝ) * h * s + h ^ 3 * s) * z 14 + (h * s ^ 2) * x 4 + (s + h ^ 2 * s) * x 10 + (s ^ 2) * x 18 + (h) * y 5 := by
  simp only [aVec055]
  rw [a_row057_23, d_row057_23, cphi_row057_23]
  field_simp
  ring

theorem bS058_23 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x y z : Fin 24 → ℝ) :
    h * s * (bVec055 h s x y z 23) = ((-1 : ℝ) * h ^ 2 * s ^ 2) * z 8 + ((-1 : ℝ) * h * s + h ^ 3 * s) * z 14 + (h * s ^ 2) * y 4 + (s + h ^ 2 * s) * y 10 + (s ^ 2) * y 18 + ((-1 : ℝ) * h) * x 5 := by
  simp only [bVec055]
  rw [a_row057_23, d_row057_23, cphi_row057_23]
  field_simp
  ring

/-! ### Seam probes required by plan058 step 2 -/

/-- Seam probe (i): a row whose ORIGINAL coefficients carry BOTH a `1/s`
and an `s/h` denominator, scaled by the lane multiplier `h * s`. -/
theorem dS058_3 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (x : Fin 24 → ℝ) :
    h * s * (D055 h s x 3) = ((-1 : ℝ) * h) * x 0 + ((-1 : ℝ) * s ^ 2) * x 10 + (s ^ 2) * x 14 := by
  rw [d_row057_3]
  field_simp
  ring

/-- Seam probe (ii): an ACTUAL squared `aVec` contribution, on the C1
masks, scaled by `D = h ^ 2 * s ^ 2`.  No `field_simp` is used here: the
scaled row is reused backwards, so `ring` sees only polynomials. -/
theorem aSqSeam058_0 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0)
    (u v ud : Fin 24 → ℝ) :
    h ^ 2 * s ^ 2 * (aVec055 h s (maskU1056 u) (maskV1056 v) (maskU1056 ud) 0) ^ 2
      = (h * s * (aVec055 h s (maskU1056 u) (maskV1056 v) (maskU1056 ud) 0)) ^ 2 := by
  ring

/-- Seam probe (iii): the SIGNED Gamma pairing contribution at slot 0 on
the C1 masks.  `Gamma055` has no denominator, so one factor of `h * s`
moves through it onto the `aVec` argument and the other stays outside. -/
theorem gammaSeam058_0 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0)
    (u v ud : Fin 24 → ℝ) :
    h ^ 2 * s ^ 2 * (maskU1056 u 0 * Gamma055 h s (aVec055 h s (maskU1056 u) (maskV1056 v) (maskU1056 ud)) 0)
      = h * s * (maskU1056 u 0 * ((s) * (h * s * (aVec055 h s (maskU1056 u) (maskV1056 v) (maskU1056 ud) 3)) + (h) * (h * s * (aVec055 h s (maskU1056 u) (maskV1056 v) (maskU1056 ud) 9)))) := by
  rw [gamma_row057_0]
  ring

/-! ### Literal-exponent reduction of `s` (plan058 step 4) -/

/-- The reduction actually REWRITES a reached goal: `s ^ 4` is the largest power
of `s` that the scaled identity can produce (each side is `D` times something
quadratic in rows of `s`-degree <= 2), and `e2`-`e4` below are literal-exponent
instances, not a universally quantified ladder that `simp` failed to match in
packet 057 (`ComponentOne057.attempt01.log`: "simp made no progress"). -/
theorem sLadder058 (h s : ℝ) (hsq : s ^ 2 = 1 - h ^ 2) :
    s ^ 2 = 1 - h ^ 2 ∧ s ^ 3 = s * (1 - h ^ 2) ∧ s ^ 4 = (1 - h ^ 2) ^ 2 := by
  refine ⟨hsq, ?_, ?_⟩
  · have t : s ^ 3 = s * s ^ 2 := by ring
    rw [t, hsq]
  · have t : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [t, hsq]

/-- A reached-goal test: a degree-4-in-`s` polynomial goal of exactly the shape
the scaled identity produces is CLOSED by the literal ladder, with no
`field_simp` and no universally quantified exponent rule. -/
theorem sReduce058_reaches (h s : ℝ) (hsq : s ^ 2 = 1 - h ^ 2) (x : ℝ) :
    s ^ 4 * x + s ^ 3 * x + s ^ 2 * x
      = (1 - h ^ 2) ^ 2 * x + s * (1 - h ^ 2) * x + (1 - h ^ 2) * x := by
  obtain ⟨e2, e3, e4⟩ := sLadder058 h s hsq
  rw [e4, e3, e2]

end KWDensity058

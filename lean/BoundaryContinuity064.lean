/-
Packet 064, helper lane B.  Endpoint continuity of the combined boundary
expression `B061` at `(h,s) = (1,0)`.

Proved from coordinatewise one-sided limits of the profiles ONLY.  No assumed
boundary continuity, no assumed B-limit or T-limit, no matrix endpoint identity,
no sign / integrability / certificate premise, no `sorry`, no `native_decide`.
Nothing here says the limit is zero; that join belongs to the parent.

Route (why this is not a 2304-entry enumeration): `quad_bridge056` turns the
action form `quad055 (T1055 h s) x` into the entry form
`quadE055 (T1e056 h s) x x`, and `T1e056 h s a b = T1055 h s (e056 b) a`, so
the 48 literal ROW lemmas below supply every one of the 2304 entries by
instantiation at the coordinate vectors.  Each row is a `rfl` row (packet 057
idiom) followed by one `fun_prop` continuity call; `h ≠ 0` is the only side
condition, because every denominator of `T1055` is a power of `h` alone (there
is no `s` in any `T1055` denominator, unlike `Td1055`).
-/
import CompactData061
import BoundaryActual056
import BoundaryDerivative055
import ModeOneData055
import ProjectorData054
import PiconeCoefficients053

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace KWBoundaryCont064

open Filter Topology KWDensity055 KWDensity056 KWProjector054 KWPicone053 KWCompact061

/-! ### Block 1: the two scalar curves along `nhdsWithin 1 (Set.Iio 1)` -/

/-- `t -> 1` one-sidedly. -/
theorem tendsto_id064 :
    Tendsto (fun t : ℝ => t) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 1) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- `s(t) = sqrt (1 - t^2) -> 0`.  Continuity of `Real.sqrt` only; no
differentiability of `sqrt` at `0` is used or available. -/
theorem tendsto_sCurve064 :
    Tendsto sCurve061 (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  have hc : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have h2 : Tendsto (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (Real.sqrt (1 - (1 : ℝ) ^ 2))) :=
    (hc.continuousAt).mono_left nhdsWithin_le_nhds
  simpa using h2

/-- Joint convergence into the parameter plane. -/
theorem tendsto_pairHS064 {L : Filter ℝ} {H S : ℝ → ℝ} {h1 s1 : ℝ}
    (hH : Tendsto H L (nhds h1)) (hS : Tendsto S L (nhds s1)) :
    Tendsto (fun t => (H t, S t)) L (nhds (h1, s1)) := by
  rw [nhds_prod_eq]
  first
    | exact hH.prod_mk hS
    | exact hH.prodMk hS
    | exact Filter.Tendsto.prod_mk hH hS

/-! ### Block 2: concatenation transports coordinatewise limits -/

/-- `cat055` is a literal slotwise concatenation, so each of the 48 coordinates
of `w t` converges to the corresponding coordinate of `cat055 u1 v1`. -/
theorem tendsto_cat064 {L : Filter ℝ} {u v : ℝ → Fin 24 → ℝ} {u1 v1 : Fin 24 → ℝ}
    (hu : ∀ i, Tendsto (fun t => u t i) L (nhds (u1 i)))
    (hv : ∀ i, Tendsto (fun t => v t i) L (nhds (v1 i))) :
    ∀ i : Fin 48, Tendsto (fun t => cat055 (u t) (v t) i) L (nhds (cat055 u1 v1 i)) := by
  intro i
  fin_cases i <;> first | exact hu _ | exact hv _

/-! ### Block 3: the projector / norm / weight factors -/

theorem tendsto_sqNorm064 {L : Filter ℝ} {W : ℝ → Fin 48 → ℝ} {x1 : Fin 48 → ℝ}
    (hW : ∀ i, Tendsto (fun t => W t i) L (nhds (x1 i))) :
    Tendsto (fun t => sqNorm054 (W t)) L (nhds (sqNorm054 x1)) := by
  simp only [sqNorm054]
  exact tendsto_finset_sum _ (fun i _ => (hW i).pow 2)

theorem tendsto_project064 {L : Filter ℝ} {W : ℝ → Fin 48 → ℝ} {x1 : Fin 48 → ℝ}
    (hW : ∀ i, Tendsto (fun t => W t i) L (nhds (x1 i))) (k : Fin 3) (i : Fin 48) :
    Tendsto (fun t => project054 k (W t) i) L (nhds (project054 k x1 i)) := by
  by_cases hk : (k : ℕ) = 1
  · by_cases hp : paired054 i
    · simp only [project054, hk, hp, if_true, ite_true]
      exact tendsto_const_nhds
    · simp only [project054, hk, hp, if_true, ite_true, if_false, ite_false]
      exact hW i
  · by_cases hp : paired054 i
    · simp only [project054, hk, hp, if_false, ite_false, if_true, ite_true]
      exact ((hW i).add (tendsto_const_nhds.mul (hW (partner054 i)))).div_const 2
    · simp only [project054, hk, hp, if_false, ite_false]
      exact tendsto_const_nhds

/-- `beta053 k h = (1-h^2)/h - k*h`; its only denominator is `h`, so it converges
at `h = 1`. -/
theorem tendsto_beta064 {L : Filter ℝ} {H : ℝ → ℝ} {h1 : ℝ} (hh : h1 ≠ 0)
    (hH : Tendsto H L (nhds h1)) (k : ℝ) :
    Tendsto (fun t => beta053 k (H t)) L (nhds (beta053 k h1)) := by
  simp only [beta053]
  exact ((tendsto_const_nhds.sub (hH.pow 2)).div hH hh).sub (tendsto_const_nhds.mul hH)

/-- The whole projected boundary weight block. -/
theorem tendsto_betaBlock064 {L : Filter ℝ} {H : ℝ → ℝ} {W : ℝ → Fin 48 → ℝ}
    {h1 : ℝ} {x1 : Fin 48 → ℝ} (hh : h1 ≠ 0) (hH : Tendsto H L (nhds h1))
    (hW : ∀ i, Tendsto (fun t => W t i) L (nhds (x1 i))) :
    Tendsto (fun t => ∑ k : Fin 3, beta053 ((k : ℕ) : ℝ) (H t)
        * sqNorm054 (project054 k (W t))) L
      (nhds (∑ k : Fin 3, beta053 ((k : ℕ) : ℝ) h1 * sqNorm054 (project054 k x1))) :=
  tendsto_finset_sum _ (fun k _ =>
    (tendsto_beta064 hh hH _).mul (tendsto_sqNorm064 (fun i => tendsto_project064 hW k i)))

/-! ### Block 4: the 48 literal rows of `T1055` (rfl rows + one `fun_prop` each) -/

theorem rowEq064_0 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 0 = (-(h)) * x 0 + ((-(s) + h ^ 2 * s) / (h)) * x 4 + ((-(s) + h ^ 2 * s) / (h)) * x 8 + (((-1 : ℝ) + h ^ 2)) * x 10 + (((1 : ℝ) + -(h ^ 2))) * x 14 + ((1 / 2 : ℝ) * s) * x 18 + (-(s)) * x 39 + (-(h)) * x 45 := rfl

theorem rowC064_0 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 0) (h1, s1) := by
  simp only [rowEq064_0]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_1 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 1 = (-(h)) * x 1 + ((s + -(h ^ 2 * s)) / (h)) * x 3 + (((1 : ℝ) + -(h ^ 2))) * x 9 + ((2 : ℝ) * s) * x 17 + ((1 / 2 : ℝ) * s) * x 19 + (((-1 : ℝ) + h ^ 2) / (h)) * x 23 + (-(s)) * x 40 + (-(h)) * x 46 := rfl

theorem rowC064_1 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 1) (h1, s1) := by
  simp only [rowEq064_1]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_2 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 2 = (-(h)) * x 2 + ((s + -(h ^ 2 * s)) / (h)) * x 6 + (((-1 : ℝ) + h ^ 2)) * x 12 + ((-2 : ℝ) * s) * x 16 + ((1 / 2 : ℝ) * s) * x 20 + (((1 : ℝ) + -(h ^ 2)) / (h)) * x 22 + (-(s)) * x 41 + (-(h)) * x 47 := rfl

theorem rowC064_2 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 2) (h1, s1) := by
  simp only [rowEq064_2]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_3 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 3 = ((s + -(h ^ 2 * s)) / (h)) * x 1 + ((-1 / 2 : ℝ) * s) * x 9 + (((-1 : ℝ) + h ^ 2)) * x 17 + (((1 : ℝ) + -(h ^ 2))) * x 19 + ((s + -(h ^ 2 * s)) / (h)) * x 23 + (h) * x 30 + (s) * x 36 := rfl

theorem rowC064_3 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 3) (h1, s1) := by
  simp only [rowEq064_3]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_4 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 4 = ((-(s) + h ^ 2 * s) / (h)) * x 0 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 8 + ((-1 / 2 : ℝ) * s) * x 10 + ((2 : ℝ) * h ^ 2 * s) * x 14 + (((-1 : ℝ) + h ^ 2)) * x 18 + (h) * x 31 + (s) * x 37 := rfl

theorem rowC064_4 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 4) (h1, s1) := by
  simp only [rowEq064_4]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_5 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 5 = (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 7 + ((-1 / 2 : ℝ) * s) * x 11 + ((-2 : ℝ) * h ^ 2 * s) * x 13 + (((1 : ℝ) + -(h ^ 2))) * x 15 + ((-(s) + h ^ 2 * s) / (h)) * x 21 + (h) * x 32 + (s) * x 38 := rfl

theorem rowC064_5 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 5) (h1, s1) := by
  simp only [rowEq064_5]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_6 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 6 = ((s + -(h ^ 2 * s)) / (h)) * x 2 + ((1 / 2 : ℝ) * s) * x 12 + (((1 : ℝ) + -(h ^ 2))) * x 16 + (((1 : ℝ) + -(h ^ 2))) * x 20 + ((-(s) + h ^ 2 * s) / (h)) * x 22 + (-(h)) * x 27 + (s) * x 33 := rfl

theorem rowC064_6 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 6) (h1, s1) := by
  simp only [rowEq064_6]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_7 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 7 = (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 5 + ((2 : ℝ) * h ^ 2 * s) * x 11 + ((1 / 2 : ℝ) * s) * x 13 + (((-1 : ℝ) + h ^ 2)) * x 15 + ((s + -(h ^ 2 * s)) / (h)) * x 21 + (-(h)) * x 28 + (s) * x 34 := rfl

theorem rowC064_7 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 7) (h1, s1) := by
  simp only [rowEq064_7]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_8 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 8 = ((-(s) + h ^ 2 * s) / (h)) * x 0 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 4 + ((-2 : ℝ) * h ^ 2 * s) * x 10 + ((1 / 2 : ℝ) * s) * x 14 + (((-1 : ℝ) + h ^ 2)) * x 18 + (-(h)) * x 29 + (s) * x 35 := rfl

theorem rowC064_8 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 8) (h1, s1) := by
  simp only [rowEq064_8]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_9 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 9 = (((1 : ℝ) + -(h ^ 2))) * x 1 + ((-1 / 2 : ℝ) * s) * x 3 + (-(h)) * x 9 + ((s + -(h ^ 2 * s)) / (h)) * x 17 + ((-(s) + h ^ 2 * s) / (h)) * x 19 + (((1 : ℝ) + -(h ^ 2))) * x 23 + (-(s)) * x 30 + (h) * x 36 := rfl

theorem rowC064_9 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 9) (h1, s1) := by
  simp only [rowEq064_9]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_10 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 10 = (((-1 : ℝ) + h ^ 2)) * x 0 + ((-1 / 2 : ℝ) * s) * x 4 + ((-2 : ℝ) * h ^ 2 * s) * x 8 + (-(h)) * x 10 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 14 + ((s + -(h ^ 2 * s)) / (h)) * x 18 + (-(s)) * x 31 + (h) * x 37 := rfl

theorem rowC064_10 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 10) (h1, s1) := by
  simp only [rowEq064_10]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_11 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 11 = ((-1 / 2 : ℝ) * s) * x 5 + ((2 : ℝ) * h ^ 2 * s) * x 7 + (-(h)) * x 11 + (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 13 + ((-(s) + h ^ 2 * s) / (h)) * x 15 + (((-1 : ℝ) + h ^ 2)) * x 21 + (-(s)) * x 32 + (h) * x 38 := rfl

theorem rowC064_11 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 11) (h1, s1) := by
  simp only [rowEq064_11]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_12 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 12 = (((-1 : ℝ) + h ^ 2)) * x 2 + ((1 / 2 : ℝ) * s) * x 6 + (-(h)) * x 12 + ((s + -(h ^ 2 * s)) / (h)) * x 16 + ((s + -(h ^ 2 * s)) / (h)) * x 20 + (((1 : ℝ) + -(h ^ 2))) * x 22 + (-(s)) * x 27 + (-(h)) * x 33 := rfl

theorem rowC064_12 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 12) (h1, s1) := by
  simp only [rowEq064_12]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_13 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 13 = ((-2 : ℝ) * h ^ 2 * s) * x 5 + ((1 / 2 : ℝ) * s) * x 7 + (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 11 + (-(h)) * x 13 + ((-(s) + h ^ 2 * s) / (h)) * x 15 + (((-1 : ℝ) + h ^ 2)) * x 21 + (-(s)) * x 28 + (-(h)) * x 34 := rfl

theorem rowC064_13 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 13) (h1, s1) := by
  simp only [rowEq064_13]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_14 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 14 = (((1 : ℝ) + -(h ^ 2))) * x 0 + ((2 : ℝ) * h ^ 2 * s) * x 4 + ((1 / 2 : ℝ) * s) * x 8 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 10 + (-(h)) * x 14 + ((-(s) + h ^ 2 * s) / (h)) * x 18 + (-(s)) * x 29 + (-(h)) * x 35 := rfl

theorem rowC064_14 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 14) (h1, s1) := by
  simp only [rowEq064_14]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_15 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 15 = (((1 : ℝ) + -(h ^ 2))) * x 5 + (((-1 : ℝ) + h ^ 2)) * x 7 + ((-(s) + h ^ 2 * s) / (h)) * x 11 + ((-(s) + h ^ 2 * s) / (h)) * x 13 + ((-1 / 2 : ℝ) * s) * x 21 + (s) * x 24 + (h) * x 42 := rfl

theorem rowC064_15 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 15) (h1, s1) := by
  simp only [rowEq064_15]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_16 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 16 = ((-2 : ℝ) * s) * x 2 + (((1 : ℝ) + -(h ^ 2))) * x 6 + ((s + -(h ^ 2 * s)) / (h)) * x 12 + (((1 : ℝ) + -(h ^ 2)) / (h)) * x 20 + ((-1 / 2 : ℝ) * s) * x 22 + (s) * x 25 + (h) * x 43 := rfl

theorem rowC064_16 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 16) (h1, s1) := by
  simp only [rowEq064_16]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_17 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 17 = ((2 : ℝ) * s) * x 1 + (((-1 : ℝ) + h ^ 2)) * x 3 + ((s + -(h ^ 2 * s)) / (h)) * x 9 + (((-1 : ℝ) + h ^ 2) / (h)) * x 19 + ((-1 / 2 : ℝ) * s) * x 23 + (s) * x 26 + (h) * x 44 := rfl

theorem rowC064_17 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 17) (h1, s1) := by
  simp only [rowEq064_17]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_18 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 18 = ((1 / 2 : ℝ) * s) * x 0 + (((-1 : ℝ) + h ^ 2)) * x 4 + (((-1 : ℝ) + h ^ 2)) * x 8 + ((s + -(h ^ 2 * s)) / (h)) * x 10 + ((-(s) + h ^ 2 * s) / (h)) * x 14 + (-(h)) * x 39 + (s) * x 45 := rfl

theorem rowC064_18 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 18) (h1, s1) := by
  simp only [rowEq064_18]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_19 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 19 = ((1 / 2 : ℝ) * s) * x 1 + (((1 : ℝ) + -(h ^ 2))) * x 3 + ((-(s) + h ^ 2 * s) / (h)) * x 9 + (((-1 : ℝ) + h ^ 2) / (h)) * x 17 + ((-2 : ℝ) * s) * x 23 + (-(h)) * x 40 + (s) * x 46 := rfl

theorem rowC064_19 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 19) (h1, s1) := by
  simp only [rowEq064_19]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_20 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 20 = ((1 / 2 : ℝ) * s) * x 2 + (((1 : ℝ) + -(h ^ 2))) * x 6 + ((s + -(h ^ 2 * s)) / (h)) * x 12 + (((1 : ℝ) + -(h ^ 2)) / (h)) * x 16 + ((2 : ℝ) * s) * x 22 + (-(h)) * x 41 + (s) * x 47 := rfl

theorem rowC064_20 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 20) (h1, s1) := by
  simp only [rowEq064_20]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_21 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 21 = ((-(s) + h ^ 2 * s) / (h)) * x 5 + ((s + -(h ^ 2 * s)) / (h)) * x 7 + (((-1 : ℝ) + h ^ 2)) * x 11 + (((-1 : ℝ) + h ^ 2)) * x 13 + ((-1 / 2 : ℝ) * s) * x 15 + (-(h)) * x 21 + (h) * x 24 + (-(s)) * x 42 := rfl

theorem rowC064_21 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 21) (h1, s1) := by
  simp only [rowEq064_21]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_22 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 22 = (((1 : ℝ) + -(h ^ 2)) / (h)) * x 2 + ((-(s) + h ^ 2 * s) / (h)) * x 6 + (((1 : ℝ) + -(h ^ 2))) * x 12 + ((-1 / 2 : ℝ) * s) * x 16 + ((2 : ℝ) * s) * x 20 + (-(h)) * x 22 + (h) * x 25 + (-(s)) * x 43 := rfl

theorem rowC064_22 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 22) (h1, s1) := by
  simp only [rowEq064_22]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_23 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 23 = (((-1 : ℝ) + h ^ 2) / (h)) * x 1 + ((s + -(h ^ 2 * s)) / (h)) * x 3 + (((1 : ℝ) + -(h ^ 2))) * x 9 + ((-1 / 2 : ℝ) * s) * x 17 + ((-2 : ℝ) * s) * x 19 + (-(h)) * x 23 + (h) * x 26 + (-(s)) * x 44 := rfl

theorem rowC064_23 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 23) (h1, s1) := by
  simp only [rowEq064_23]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_24 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 24 = (s) * x 15 + (h) * x 21 + (-(h)) * x 24 + ((-(s) + h ^ 2 * s) / (h)) * x 28 + ((-(s) + h ^ 2 * s) / (h)) * x 32 + (((-1 : ℝ) + h ^ 2)) * x 34 + (((1 : ℝ) + -(h ^ 2))) * x 38 + ((1 / 2 : ℝ) * s) * x 42 := rfl

theorem rowC064_24 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 24) (h1, s1) := by
  simp only [rowEq064_24]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_25 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 25 = (s) * x 16 + (h) * x 22 + (-(h)) * x 25 + ((s + -(h ^ 2 * s)) / (h)) * x 27 + (((1 : ℝ) + -(h ^ 2))) * x 33 + ((2 : ℝ) * s) * x 41 + ((1 / 2 : ℝ) * s) * x 43 + (((-1 : ℝ) + h ^ 2) / (h)) * x 47 := rfl

theorem rowC064_25 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 25) (h1, s1) := by
  simp only [rowEq064_25]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_26 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 26 = (s) * x 17 + (h) * x 23 + (-(h)) * x 26 + ((s + -(h ^ 2 * s)) / (h)) * x 30 + (((-1 : ℝ) + h ^ 2)) * x 36 + ((-2 : ℝ) * s) * x 40 + ((1 / 2 : ℝ) * s) * x 44 + (((1 : ℝ) + -(h ^ 2)) / (h)) * x 46 := rfl

theorem rowC064_26 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 26) (h1, s1) := by
  simp only [rowEq064_26]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_27 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 27 = (-(h)) * x 6 + (-(s)) * x 12 + ((s + -(h ^ 2 * s)) / (h)) * x 25 + ((-1 / 2 : ℝ) * s) * x 33 + (((-1 : ℝ) + h ^ 2)) * x 41 + (((1 : ℝ) + -(h ^ 2))) * x 43 + ((s + -(h ^ 2 * s)) / (h)) * x 47 := rfl

theorem rowC064_27 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 27) (h1, s1) := by
  simp only [rowEq064_27]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_28 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 28 = (-(h)) * x 7 + (-(s)) * x 13 + ((-(s) + h ^ 2 * s) / (h)) * x 24 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 32 + ((-1 / 2 : ℝ) * s) * x 34 + ((2 : ℝ) * h ^ 2 * s) * x 38 + (((-1 : ℝ) + h ^ 2)) * x 42 := rfl

theorem rowC064_28 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 28) (h1, s1) := by
  simp only [rowEq064_28]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_29 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 29 = (-(h)) * x 8 + (-(s)) * x 14 + (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 31 + ((-1 / 2 : ℝ) * s) * x 35 + ((-2 : ℝ) * h ^ 2 * s) * x 37 + (((1 : ℝ) + -(h ^ 2))) * x 39 + ((-(s) + h ^ 2 * s) / (h)) * x 45 := rfl

theorem rowC064_29 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 29) (h1, s1) := by
  simp only [rowEq064_29]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_30 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 30 = (h) * x 3 + (-(s)) * x 9 + ((s + -(h ^ 2 * s)) / (h)) * x 26 + ((1 / 2 : ℝ) * s) * x 36 + (((1 : ℝ) + -(h ^ 2))) * x 40 + (((1 : ℝ) + -(h ^ 2))) * x 44 + ((-(s) + h ^ 2 * s) / (h)) * x 46 := rfl

theorem rowC064_30 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 30) (h1, s1) := by
  simp only [rowEq064_30]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_31 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 31 = (h) * x 4 + (-(s)) * x 10 + (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 29 + ((2 : ℝ) * h ^ 2 * s) * x 35 + ((1 / 2 : ℝ) * s) * x 37 + (((-1 : ℝ) + h ^ 2)) * x 39 + ((s + -(h ^ 2 * s)) / (h)) * x 45 := rfl

theorem rowC064_31 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 31) (h1, s1) := by
  simp only [rowEq064_31]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_32 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 32 = (h) * x 5 + (-(s)) * x 11 + ((-(s) + h ^ 2 * s) / (h)) * x 24 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 28 + ((-2 : ℝ) * h ^ 2 * s) * x 34 + ((1 / 2 : ℝ) * s) * x 38 + (((-1 : ℝ) + h ^ 2)) * x 42 := rfl

theorem rowC064_32 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 32) (h1, s1) := by
  simp only [rowEq064_32]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_33 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 33 = (s) * x 6 + (-(h)) * x 12 + (((1 : ℝ) + -(h ^ 2))) * x 25 + ((-1 / 2 : ℝ) * s) * x 27 + (-(h)) * x 33 + ((s + -(h ^ 2 * s)) / (h)) * x 41 + ((-(s) + h ^ 2 * s) / (h)) * x 43 + (((1 : ℝ) + -(h ^ 2))) * x 47 := rfl

theorem rowC064_33 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 33) (h1, s1) := by
  simp only [rowEq064_33]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_34 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 34 = (s) * x 7 + (-(h)) * x 13 + (((-1 : ℝ) + h ^ 2)) * x 24 + ((-1 / 2 : ℝ) * s) * x 28 + ((-2 : ℝ) * h ^ 2 * s) * x 32 + (-(h)) * x 34 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 38 + ((s + -(h ^ 2 * s)) / (h)) * x 42 := rfl

theorem rowC064_34 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 34) (h1, s1) := by
  simp only [rowEq064_34]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_35 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 35 = (s) * x 8 + (-(h)) * x 14 + ((-1 / 2 : ℝ) * s) * x 29 + ((2 : ℝ) * h ^ 2 * s) * x 31 + (-(h)) * x 35 + (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 37 + ((-(s) + h ^ 2 * s) / (h)) * x 39 + (((-1 : ℝ) + h ^ 2)) * x 45 := rfl

theorem rowC064_35 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 35) (h1, s1) := by
  simp only [rowEq064_35]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_36 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 36 = (s) * x 3 + (h) * x 9 + (((-1 : ℝ) + h ^ 2)) * x 26 + ((1 / 2 : ℝ) * s) * x 30 + (-(h)) * x 36 + ((s + -(h ^ 2 * s)) / (h)) * x 40 + ((s + -(h ^ 2 * s)) / (h)) * x 44 + (((1 : ℝ) + -(h ^ 2))) * x 46 := rfl

theorem rowC064_36 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 36) (h1, s1) := by
  simp only [rowEq064_36]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_37 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 37 = (s) * x 4 + (h) * x 10 + ((-2 : ℝ) * h ^ 2 * s) * x 29 + ((1 / 2 : ℝ) * s) * x 31 + (((1 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) / (h)) * x 35 + (-(h)) * x 37 + ((-(s) + h ^ 2 * s) / (h)) * x 39 + (((-1 : ℝ) + h ^ 2)) * x 45 := rfl

theorem rowC064_37 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 37) (h1, s1) := by
  simp only [rowEq064_37]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_38 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 38 = (s) * x 5 + (h) * x 11 + (((1 : ℝ) + -(h ^ 2))) * x 24 + ((2 : ℝ) * h ^ 2 * s) * x 28 + ((1 / 2 : ℝ) * s) * x 32 + (((-1 : ℝ) + -(h ^ 2) + (2 : ℝ) * h ^ 4) / (h)) * x 34 + (-(h)) * x 38 + ((-(s) + h ^ 2 * s) / (h)) * x 42 := rfl

theorem rowC064_38 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 38) (h1, s1) := by
  simp only [rowEq064_38]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_39 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 39 = (-(s)) * x 0 + (-(h)) * x 18 + (((1 : ℝ) + -(h ^ 2))) * x 29 + (((-1 : ℝ) + h ^ 2)) * x 31 + ((-(s) + h ^ 2 * s) / (h)) * x 35 + ((-(s) + h ^ 2 * s) / (h)) * x 37 + ((-1 / 2 : ℝ) * s) * x 45 := rfl

theorem rowC064_39 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 39) (h1, s1) := by
  simp only [rowEq064_39]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_40 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 40 = (-(s)) * x 1 + (-(h)) * x 19 + ((-2 : ℝ) * s) * x 26 + (((1 : ℝ) + -(h ^ 2))) * x 30 + ((s + -(h ^ 2 * s)) / (h)) * x 36 + (((1 : ℝ) + -(h ^ 2)) / (h)) * x 44 + ((-1 / 2 : ℝ) * s) * x 46 := rfl

theorem rowC064_40 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 40) (h1, s1) := by
  simp only [rowEq064_40]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_41 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 41 = (-(s)) * x 2 + (-(h)) * x 20 + ((2 : ℝ) * s) * x 25 + (((-1 : ℝ) + h ^ 2)) * x 27 + ((s + -(h ^ 2 * s)) / (h)) * x 33 + (((-1 : ℝ) + h ^ 2) / (h)) * x 43 + ((-1 / 2 : ℝ) * s) * x 47 := rfl

theorem rowC064_41 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 41) (h1, s1) := by
  simp only [rowEq064_41]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_42 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 42 = (h) * x 15 + (-(s)) * x 21 + ((1 / 2 : ℝ) * s) * x 24 + (((-1 : ℝ) + h ^ 2)) * x 28 + (((-1 : ℝ) + h ^ 2)) * x 32 + ((s + -(h ^ 2 * s)) / (h)) * x 34 + ((-(s) + h ^ 2 * s) / (h)) * x 38 := rfl

theorem rowC064_42 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 42) (h1, s1) := by
  simp only [rowEq064_42]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_43 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 43 = (h) * x 16 + (-(s)) * x 22 + ((1 / 2 : ℝ) * s) * x 25 + (((1 : ℝ) + -(h ^ 2))) * x 27 + ((-(s) + h ^ 2 * s) / (h)) * x 33 + (((-1 : ℝ) + h ^ 2) / (h)) * x 41 + ((-2 : ℝ) * s) * x 47 := rfl

theorem rowC064_43 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 43) (h1, s1) := by
  simp only [rowEq064_43]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_44 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 44 = (h) * x 17 + (-(s)) * x 23 + ((1 / 2 : ℝ) * s) * x 26 + (((1 : ℝ) + -(h ^ 2))) * x 30 + ((s + -(h ^ 2 * s)) / (h)) * x 36 + (((1 : ℝ) + -(h ^ 2)) / (h)) * x 40 + ((2 : ℝ) * s) * x 46 := rfl

theorem rowC064_44 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 44) (h1, s1) := by
  simp only [rowEq064_44]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_45 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 45 = (-(h)) * x 0 + (s) * x 18 + ((-(s) + h ^ 2 * s) / (h)) * x 29 + ((s + -(h ^ 2 * s)) / (h)) * x 31 + (((-1 : ℝ) + h ^ 2)) * x 35 + (((-1 : ℝ) + h ^ 2)) * x 37 + ((-1 / 2 : ℝ) * s) * x 39 + (-(h)) * x 45 := rfl

theorem rowC064_45 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 45) (h1, s1) := by
  simp only [rowEq064_45]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_46 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 46 = (-(h)) * x 1 + (s) * x 19 + (((1 : ℝ) + -(h ^ 2)) / (h)) * x 26 + ((-(s) + h ^ 2 * s) / (h)) * x 30 + (((1 : ℝ) + -(h ^ 2))) * x 36 + ((-1 / 2 : ℝ) * s) * x 40 + ((2 : ℝ) * s) * x 44 + (-(h)) * x 46 := rfl

theorem rowC064_46 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 46) (h1, s1) := by
  simp only [rowEq064_46]
  fun_prop (disch := first | exact hh | simpa using hh)

theorem rowEq064_47 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 47 = (-(h)) * x 2 + (s) * x 20 + (((-1 : ℝ) + h ^ 2) / (h)) * x 25 + ((s + -(h ^ 2 * s)) / (h)) * x 27 + (((1 : ℝ) + -(h ^ 2))) * x 33 + ((-1 / 2 : ℝ) * s) * x 41 + ((-2 : ℝ) * s) * x 43 + (-(h)) * x 47 := rfl

theorem rowC064_47 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x 47) (h1, s1) := by
  simp only [rowEq064_47]
  fun_prop (disch := first | exact hh | simpa using hh)

/-! ### Block 5: rows to entries to the quadratic form -/

/-- Every row of the boundary action is continuous in `(h,s)` wherever `h ≠ 0`. -/
theorem T1055_apply_continuousAt064 {h1 s1 : ℝ} (hh : h1 ≠ 0) (x : Fin 48 → ℝ) (a : Fin 48) :
    ContinuousAt (fun p : ℝ × ℝ => T1055 p.1 p.2 x a) (h1, s1) := by
  fin_cases a
  exacts [rowC064_0 hh x, rowC064_1 hh x, rowC064_2 hh x, rowC064_3 hh x, rowC064_4 hh x, rowC064_5 hh x, rowC064_6 hh x, rowC064_7 hh x, rowC064_8 hh x, rowC064_9 hh x, rowC064_10 hh x, rowC064_11 hh x, rowC064_12 hh x, rowC064_13 hh x, rowC064_14 hh x, rowC064_15 hh x, rowC064_16 hh x, rowC064_17 hh x, rowC064_18 hh x, rowC064_19 hh x, rowC064_20 hh x, rowC064_21 hh x, rowC064_22 hh x, rowC064_23 hh x, rowC064_24 hh x, rowC064_25 hh x, rowC064_26 hh x, rowC064_27 hh x, rowC064_28 hh x, rowC064_29 hh x, rowC064_30 hh x, rowC064_31 hh x, rowC064_32 hh x, rowC064_33 hh x, rowC064_34 hh x, rowC064_35 hh x, rowC064_36 hh x, rowC064_37 hh x, rowC064_38 hh x, rowC064_39 hh x, rowC064_40 hh x, rowC064_41 hh x, rowC064_42 hh x, rowC064_43 hh x, rowC064_44 hh x, rowC064_45 hh x, rowC064_46 hh x, rowC064_47 hh x]

/-- All 2304 entries of the accepted entry family, by instantiation at the
coordinate vectors `e056 b`.  No entry enumeration. -/
theorem T1e_continuousAt064 {h1 s1 : ℝ} (hh : h1 ≠ 0) (a b : Fin 48) :
    ContinuousAt (fun p : ℝ × ℝ => T1e056 p.1 p.2 a b) (h1, s1) := by
  first
    | exact T1055_apply_continuousAt064 hh (e056 b) a
    | (simp only [T1e056]; exact T1055_apply_continuousAt064 hh (e056 b) a)

theorem T1e_tendsto064 {L : Filter ℝ} {H S : ℝ → ℝ} {h1 s1 : ℝ} (hh : h1 ≠ 0)
    (hH : Tendsto H L (nhds h1)) (hS : Tendsto S L (nhds s1)) (a b : Fin 48) :
    Tendsto (fun t => T1e056 (H t) (S t) a b) L (nhds (T1e056 h1 s1 a b)) := by
  have hcomp := (T1e_continuousAt064 hh a b).tendsto.comp (tendsto_pairHS064 hH hS)
  first
    | exact hcomp
    | simpa [Function.comp_def] using hcomp

/-- The boundary quadratic form converges, with a moving vector argument. -/
theorem quadT_tendsto064 {L : Filter ℝ} {H S : ℝ → ℝ} {W : ℝ → Fin 48 → ℝ}
    {h1 s1 : ℝ} {x1 : Fin 48 → ℝ} (hh : h1 ≠ 0)
    (hH : Tendsto H L (nhds h1)) (hS : Tendsto S L (nhds s1))
    (hW : ∀ i, Tendsto (fun t => W t i) L (nhds (x1 i))) :
    Tendsto (fun t => quad055 (T1055 (H t) (S t)) (W t)) L
      (nhds (quad055 (T1055 h1 s1) x1)) := by
  simp only [quad_bridge056, quadE055]
  exact tendsto_finset_sum _ (fun a _ => tendsto_finset_sum _ (fun b _ =>
    (hW a).mul ((T1e_tendsto064 hh hH hS a b).mul (hW b))))

/-! ### Block 6: the delivered endpoint limit -/

/-- Coordinatewise one-sided limits of the profiles force the combined boundary
expression to converge to its literal endpoint value at (h,s) = (1,0). -/
theorem B061_tendsto_endpoint064
    (u v : ℝ → Fin 24 → ℝ) (u1 v1 : Fin 24 → ℝ)
    (hu : ∀ i, Filter.Tendsto (fun t => u t i)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (u1 i)))
    (hv : ∀ i, Filter.Tendsto (fun t => v t i)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (v1 i))) :
    Filter.Tendsto (KWCompact061.B061 u v)
      (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (KWDensity055.quad055 (KWDensity055.T1055 1 0) (KWDensity055.cat055 u1 v1)
        + ∑ k : Fin 3, KWPicone053.beta053 ((k : ℕ) : ℝ) 1
            * KWProjector054.sqNorm054
                (KWProjector054.project054 k (KWDensity055.cat055 u1 v1)))) := by
  have hw := tendsto_cat064 hu hv
  have hmain :=
    (quadT_tendsto064 (W := fun t => cat055 (u t) (v t)) (x1 := cat055 u1 v1)
        one_ne_zero tendsto_id064 tendsto_sCurve064 hw).add
      (tendsto_betaBlock064 (W := fun t => cat055 (u t) (v t)) (x1 := cat055 u1 v1)
        one_ne_zero tendsto_id064 hw)
  exact hmain

end KWBoundaryCont064

#print axioms KWBoundaryCont064.tendsto_id064
#print axioms KWBoundaryCont064.tendsto_sCurve064
#print axioms KWBoundaryCont064.tendsto_cat064
#print axioms KWBoundaryCont064.tendsto_sqNorm064
#print axioms KWBoundaryCont064.tendsto_project064
#print axioms KWBoundaryCont064.tendsto_beta064
#print axioms KWBoundaryCont064.tendsto_betaBlock064
#print axioms KWBoundaryCont064.T1055_apply_continuousAt064
#print axioms KWBoundaryCont064.T1e_continuousAt064
#print axioms KWBoundaryCont064.T1e_tendsto064
#print axioms KWBoundaryCont064.quadT_tendsto064
#print axioms KWBoundaryCont064.B061_tendsto_endpoint064

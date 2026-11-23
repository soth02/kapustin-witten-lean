/-
Packet 056, helper B (derivative lane).  Output object: the ACTUAL entrywise /
row-wise derivative of the accepted boundary matrix `T1055` along the genuine
curve `s(t) = Real.sqrt (1 - t ^ 2)` on `0 < h < 1`, with the genuine `s' = -h/s`,
plus the action-to-entry bridge for `T1055` and `Td1055` and the resulting
`quad055 = quadE055` bridges.

Nothing here restates or re-proves `KWDensity055.hasDerivAt_quadE055`; that
accepted generic product rule is imported and used as-is.  `ModeOneData055` is
imported as the accepted compiled object; no literal is re-generated here.

Structure (why this is not a 2304-case enumeration): the derivative is proved at
the level of the ACTION on an arbitrary vector `x`, one lemma per matrix ROW (48),
each row assembled from the 18 distinct coefficient shapes that actually occur.
The entry family `T1e056 h s a b := T1055 h s (e056 b) a` then inherits the
derivative for every (a,b) by instantiating the row lemma at `x := e056 b`.

NOT PROVED HERE: the actual symmetry `T1e056 h s a b = T1e056 h s b a`.  The
final assembly below therefore carries it as an explicit hypothesis and is NOT
the unconditional target `boundary_derivative_actual056`.
-/
import ModeOneData055
import BoundaryDerivative055
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWDensity056

open KWDensity055
open Finset

/-- Transport of a `HasDerivAt` along an equality of the derivative value. -/
theorem deriv_eq056 {f : ℝ → ℝ} {d d' x : ℝ} (hf : HasDerivAt f d x) (hd : d = d') :
    HasDerivAt f d' x := hd ▸ hf

/-- The genuine height curve derivative: `s(t) = √(1-t²)`, `s' = -h/s`. -/
theorem hasDerivAt_s056 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => Real.sqrt (1 - r ^ 2)) (-h / Real.sqrt (1 - h ^ 2)) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * h)) h := by
    simpa using (hasDerivAt_pow 2 h).const_sub 1
  have h2 := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp h h1
  refine deriv_eq056 h2 ?_
  field_simp
  ring

/-- Coordinate vectors of `Fin 48 → ℝ`. -/
noncomputable def e056 (b : Fin 48) : Fin 48 → ℝ := fun c => if c = b then 1 else 0

/-- Actual entry family of the accepted boundary action `T1055`. -/
noncomputable def T1e056 (h s : ℝ) (a b : Fin 48) : ℝ := T1055 h s (e056 b) a

/-- Actual entry family of the accepted coefficient-derivative action `Td1055`. -/
noncomputable def Td1e056 (h s : ℝ) (a b : Fin 48) : ℝ := Td1055 h s (e056 b) a

theorem pair_e056 (x : Fin 48 → ℝ) (b : Fin 48) : pair055 x (e056 b) = x b := by
  simp [pair055, e056]

theorem pair_e056' (y : Fin 48 → ℝ) (a : Fin 48) : pair055 (e056 a) y = y a := by
  simp [pair055, e056]

/-! ### The 18 coefficient shapes that actually occur, with their genuine derivatives -/

/-! ### ACTUAL symmetry of the accepted boundary action -/

theorem pair_expand056 (x y : Fin 48 → ℝ) :
    pair055 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 + x 6 * y 6 + x 7 * y 7 + x 8 * y 8 + x 9 * y 9 + x 10 * y 10 + x 11 * y 11 + x 12 * y 12 + x 13 * y 13 + x 14 * y 14 + x 15 * y 15 + x 16 * y 16 + x 17 * y 17 + x 18 * y 18 + x 19 * y 19 + x 20 * y 20 + x 21 * y 21 + x 22 * y 22 + x 23 * y 23 + x 24 * y 24 + x 25 * y 25 + x 26 * y 26 + x 27 * y 27 + x 28 * y 28 + x 29 * y 29 + x 30 * y 30 + x 31 * y 31 + x 32 * y 32 + x 33 * y 33 + x 34 * y 34 + x 35 * y 35 + x 36 * y 36 + x 37 * y 37 + x 38 * y 38 + x 39 * y 39 + x 40 * y 40 + x 41 * y 41 + x 42 * y 42 + x 43 * y 43 + x 44 * y 44 + x 45 * y 45 + x 46 * y 46 + x 47 * y 47 := by
  first
    | (simp [pair055, Fin.sum_univ_succ]; done)
    | (simp [pair055, Fin.sum_univ_succ]; ring)

/-- ACTUAL self-adjointness of the accepted boundary action `T1055`, for all
`h s` and all vectors.  Proved from the literal rows, not assumed. -/
theorem selfAdjoint056 (h s : ℝ) (x y : Fin 48 → ℝ) :
    pair055 x (T1055 h s y) = pair055 (T1055 h s x) y := by
  rw [pair_expand056, pair_expand056]
  simp only [T1055]
  ring

/-- ACTUAL entry symmetry for every (a,b): self-adjointness read at the
coordinate vectors.  No 2304-entry enumeration. -/
theorem T1e_symm056 (h s : ℝ) (a b : Fin 48) : T1e056 h s a b = T1e056 h s b a := by
  have key := selfAdjoint056 h s (e056 a) (e056 b)
  rwa [pair_e056' (T1055 h s (e056 b)) a, pair_e056 (T1055 h s (e056 a)) b] at key

theorem cd056_00 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => (-(r))) (((-1 : ℝ))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 (hp1.neg) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_01 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => ((-(Real.sqrt (1 - r ^ 2)) + r ^ 2 * Real.sqrt (1 - r ^ 2)) / (r))) (((Real.sqrt (1 - h ^ 2) + (2 : ℝ) * h ^ 2 * Real.sqrt (1 - h ^ 2)) / (h ^ 2))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 ((hS.neg.add (hp2.mul hS)).div hp1 hh0) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_02 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => (((-1 : ℝ) + r ^ 2))) (((2 : ℝ) * h)) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 (hp2.const_add (-1 : ℝ)) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_03 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => (((1 : ℝ) + -(r ^ 2)))) (((-2 : ℝ) * h)) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 ((hp2.neg).const_add (1 : ℝ)) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_04 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => ((1 / 2 : ℝ) * Real.sqrt (1 - r ^ 2))) (((-1 / 2 : ℝ) * h / (Real.sqrt (1 - h ^ 2)))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 (hS.const_mul (1 / 2 : ℝ)) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_05 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => (-(Real.sqrt (1 - r ^ 2)))) ((h / (Real.sqrt (1 - h ^ 2)))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 (hS.neg) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_06 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => ((Real.sqrt (1 - r ^ 2) + -(r ^ 2 * Real.sqrt (1 - r ^ 2))) / (r))) (((-(Real.sqrt (1 - h ^ 2)) + (-2 : ℝ) * h ^ 2 * Real.sqrt (1 - h ^ 2)) / (h ^ 2))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 ((hS.add ((hp2.mul hS).neg)).div hp1 hh0) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_07 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => ((2 : ℝ) * Real.sqrt (1 - r ^ 2))) (((-2 : ℝ) * h / (Real.sqrt (1 - h ^ 2)))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 (hS.const_mul (2 : ℝ)) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_08 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => (((-1 : ℝ) + r ^ 2) / (r))) ((((1 : ℝ) + h ^ 2) / (h ^ 2))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 ((hp2.const_add (-1 : ℝ)).div hp1 hh0) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_09 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => ((-2 : ℝ) * Real.sqrt (1 - r ^ 2))) (((2 : ℝ) * h / (Real.sqrt (1 - h ^ 2)))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 (hS.const_mul (-2 : ℝ)) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_10 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => (((1 : ℝ) + -(r ^ 2)) / (r))) ((((-1 : ℝ) + -(h ^ 2)) / (h ^ 2))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 (((hp2.neg).const_add (1 : ℝ)).div hp1 hh0) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_11 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => ((-1 / 2 : ℝ) * Real.sqrt (1 - r ^ 2))) (((1 / 2 : ℝ) * h / (Real.sqrt (1 - h ^ 2)))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 (hS.const_mul (-1 / 2 : ℝ)) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_12 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => (r)) (((1 : ℝ))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 (hp1) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_13 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => (Real.sqrt (1 - r ^ 2))) ((-(h) / (Real.sqrt (1 - h ^ 2)))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 (hS) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_14 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => (((-1 : ℝ) + -(r ^ 2) + (2 : ℝ) * r ^ 4) / (r))) ((((1 : ℝ) + -(h ^ 2) + (6 : ℝ) * h ^ 4) / (h ^ 2))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 ((((hp2.neg).const_add (-1 : ℝ)).add (hp4.const_mul (2 : ℝ))).div hp1 hh0) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_15 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => ((2 : ℝ) * r ^ 2 * Real.sqrt (1 - r ^ 2))) ((((4 : ℝ) * h + (-6 : ℝ) * h ^ 3) / (Real.sqrt (1 - h ^ 2)))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 ((hp2.const_mul (2 : ℝ)).mul hS) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_16 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => (((1 : ℝ) + r ^ 2 + (-2 : ℝ) * r ^ 4) / (r))) ((((-1 : ℝ) + h ^ 2 + (-6 : ℝ) * h ^ 4) / (h ^ 2))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 (((hp2.const_add (1 : ℝ)).add (hp4.const_mul (-2 : ℝ))).div hp1 hh0) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

theorem cd056_17 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun r : ℝ => ((-2 : ℝ) * r ^ 2 * Real.sqrt (1 - r ^ 2))) ((((-4 : ℝ) * h + (6 : ℝ) * h ^ 3) / (Real.sqrt (1 - h ^ 2)))) h := by
  have hpos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hsne : Real.sqrt (1 - h ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hpos.le
  have hs3 : Real.sqrt (1 - h ^ 2) ^ 3 = (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) := by
    have e3 : Real.sqrt (1 - h ^ 2) ^ 3
        = Real.sqrt (1 - h ^ 2) ^ 2 * Real.sqrt (1 - h ^ 2) := by ring
    rw [e3, hs2]
  have hp1 : HasDerivAt (fun r : ℝ => r) 1 h := hasDerivAt_id h
  have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have hp4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * h ^ 3) h := by simpa using hasDerivAt_pow 4 h
  have hS := hasDerivAt_s056 h hh hh1
  refine deriv_eq056 ((hp2.const_mul (-2 : ℝ)).mul hS) ?_
  first
    | rfl
    | (field_simp; ring_nf; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; ring)
    | (field_simp; ring_nf; rw [hs3, hs2]; ring)
    | (field_simp; ring_nf; rw [hs3]; rw [hs2]; ring)
    | (field_simp; ring_nf; rw [hs2])
    | (field_simp; ring)
    | field_simp
    | ring

/-! ### Row-wise derivative of the actual action along `s(t) = √(1-t²)` -/

theorem dRow056_0 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 0)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 0) h :=
  ((((((((cd056_00 h hh hh1).mul_const (x 0)).add ((cd056_01 h hh hh1).mul_const (x 4))).add ((cd056_01 h hh hh1).mul_const (x 8))).add ((cd056_02 h hh hh1).mul_const (x 10))).add ((cd056_03 h hh hh1).mul_const (x 14))).add ((cd056_04 h hh hh1).mul_const (x 18))).add ((cd056_05 h hh hh1).mul_const (x 39))).add ((cd056_00 h hh hh1).mul_const (x 45))

theorem dRow056_1 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 1)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 1) h :=
  ((((((((cd056_00 h hh hh1).mul_const (x 1)).add ((cd056_06 h hh hh1).mul_const (x 3))).add ((cd056_03 h hh hh1).mul_const (x 9))).add ((cd056_07 h hh hh1).mul_const (x 17))).add ((cd056_04 h hh hh1).mul_const (x 19))).add ((cd056_08 h hh hh1).mul_const (x 23))).add ((cd056_05 h hh hh1).mul_const (x 40))).add ((cd056_00 h hh hh1).mul_const (x 46))

theorem dRow056_2 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 2)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 2) h :=
  ((((((((cd056_00 h hh hh1).mul_const (x 2)).add ((cd056_06 h hh hh1).mul_const (x 6))).add ((cd056_02 h hh hh1).mul_const (x 12))).add ((cd056_09 h hh hh1).mul_const (x 16))).add ((cd056_04 h hh hh1).mul_const (x 20))).add ((cd056_10 h hh hh1).mul_const (x 22))).add ((cd056_05 h hh hh1).mul_const (x 41))).add ((cd056_00 h hh hh1).mul_const (x 47))

theorem dRow056_3 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 3)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 3) h :=
  (((((((cd056_06 h hh hh1).mul_const (x 1)).add ((cd056_11 h hh hh1).mul_const (x 9))).add ((cd056_02 h hh hh1).mul_const (x 17))).add ((cd056_03 h hh hh1).mul_const (x 19))).add ((cd056_06 h hh hh1).mul_const (x 23))).add ((cd056_12 h hh hh1).mul_const (x 30))).add ((cd056_13 h hh hh1).mul_const (x 36))

theorem dRow056_4 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 4)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 4) h :=
  (((((((cd056_01 h hh hh1).mul_const (x 0)).add ((cd056_14 h hh hh1).mul_const (x 8))).add ((cd056_11 h hh hh1).mul_const (x 10))).add ((cd056_15 h hh hh1).mul_const (x 14))).add ((cd056_02 h hh hh1).mul_const (x 18))).add ((cd056_12 h hh hh1).mul_const (x 31))).add ((cd056_13 h hh hh1).mul_const (x 37))

theorem dRow056_5 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 5)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 5) h :=
  (((((((cd056_16 h hh hh1).mul_const (x 7)).add ((cd056_11 h hh hh1).mul_const (x 11))).add ((cd056_17 h hh hh1).mul_const (x 13))).add ((cd056_03 h hh hh1).mul_const (x 15))).add ((cd056_01 h hh hh1).mul_const (x 21))).add ((cd056_12 h hh hh1).mul_const (x 32))).add ((cd056_13 h hh hh1).mul_const (x 38))

theorem dRow056_6 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 6)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 6) h :=
  (((((((cd056_06 h hh hh1).mul_const (x 2)).add ((cd056_04 h hh hh1).mul_const (x 12))).add ((cd056_03 h hh hh1).mul_const (x 16))).add ((cd056_03 h hh hh1).mul_const (x 20))).add ((cd056_01 h hh hh1).mul_const (x 22))).add ((cd056_00 h hh hh1).mul_const (x 27))).add ((cd056_13 h hh hh1).mul_const (x 33))

theorem dRow056_7 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 7)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 7) h :=
  (((((((cd056_16 h hh hh1).mul_const (x 5)).add ((cd056_15 h hh hh1).mul_const (x 11))).add ((cd056_04 h hh hh1).mul_const (x 13))).add ((cd056_02 h hh hh1).mul_const (x 15))).add ((cd056_06 h hh hh1).mul_const (x 21))).add ((cd056_00 h hh hh1).mul_const (x 28))).add ((cd056_13 h hh hh1).mul_const (x 34))

theorem dRow056_8 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 8)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 8) h :=
  (((((((cd056_01 h hh hh1).mul_const (x 0)).add ((cd056_14 h hh hh1).mul_const (x 4))).add ((cd056_17 h hh hh1).mul_const (x 10))).add ((cd056_04 h hh hh1).mul_const (x 14))).add ((cd056_02 h hh hh1).mul_const (x 18))).add ((cd056_00 h hh hh1).mul_const (x 29))).add ((cd056_13 h hh hh1).mul_const (x 35))

theorem dRow056_9 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 9)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 9) h :=
  ((((((((cd056_03 h hh hh1).mul_const (x 1)).add ((cd056_11 h hh hh1).mul_const (x 3))).add ((cd056_00 h hh hh1).mul_const (x 9))).add ((cd056_06 h hh hh1).mul_const (x 17))).add ((cd056_01 h hh hh1).mul_const (x 19))).add ((cd056_03 h hh hh1).mul_const (x 23))).add ((cd056_05 h hh hh1).mul_const (x 30))).add ((cd056_12 h hh hh1).mul_const (x 36))

theorem dRow056_10 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 10)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 10) h :=
  ((((((((cd056_02 h hh hh1).mul_const (x 0)).add ((cd056_11 h hh hh1).mul_const (x 4))).add ((cd056_17 h hh hh1).mul_const (x 8))).add ((cd056_00 h hh hh1).mul_const (x 10))).add ((cd056_14 h hh hh1).mul_const (x 14))).add ((cd056_06 h hh hh1).mul_const (x 18))).add ((cd056_05 h hh hh1).mul_const (x 31))).add ((cd056_12 h hh hh1).mul_const (x 37))

theorem dRow056_11 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 11)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 11) h :=
  ((((((((cd056_11 h hh hh1).mul_const (x 5)).add ((cd056_15 h hh hh1).mul_const (x 7))).add ((cd056_00 h hh hh1).mul_const (x 11))).add ((cd056_16 h hh hh1).mul_const (x 13))).add ((cd056_01 h hh hh1).mul_const (x 15))).add ((cd056_02 h hh hh1).mul_const (x 21))).add ((cd056_05 h hh hh1).mul_const (x 32))).add ((cd056_12 h hh hh1).mul_const (x 38))

theorem dRow056_12 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 12)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 12) h :=
  ((((((((cd056_02 h hh hh1).mul_const (x 2)).add ((cd056_04 h hh hh1).mul_const (x 6))).add ((cd056_00 h hh hh1).mul_const (x 12))).add ((cd056_06 h hh hh1).mul_const (x 16))).add ((cd056_06 h hh hh1).mul_const (x 20))).add ((cd056_03 h hh hh1).mul_const (x 22))).add ((cd056_05 h hh hh1).mul_const (x 27))).add ((cd056_00 h hh hh1).mul_const (x 33))

theorem dRow056_13 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 13)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 13) h :=
  ((((((((cd056_17 h hh hh1).mul_const (x 5)).add ((cd056_04 h hh hh1).mul_const (x 7))).add ((cd056_16 h hh hh1).mul_const (x 11))).add ((cd056_00 h hh hh1).mul_const (x 13))).add ((cd056_01 h hh hh1).mul_const (x 15))).add ((cd056_02 h hh hh1).mul_const (x 21))).add ((cd056_05 h hh hh1).mul_const (x 28))).add ((cd056_00 h hh hh1).mul_const (x 34))

theorem dRow056_14 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 14)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 14) h :=
  ((((((((cd056_03 h hh hh1).mul_const (x 0)).add ((cd056_15 h hh hh1).mul_const (x 4))).add ((cd056_04 h hh hh1).mul_const (x 8))).add ((cd056_14 h hh hh1).mul_const (x 10))).add ((cd056_00 h hh hh1).mul_const (x 14))).add ((cd056_01 h hh hh1).mul_const (x 18))).add ((cd056_05 h hh hh1).mul_const (x 29))).add ((cd056_00 h hh hh1).mul_const (x 35))

theorem dRow056_15 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 15)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 15) h :=
  (((((((cd056_03 h hh hh1).mul_const (x 5)).add ((cd056_02 h hh hh1).mul_const (x 7))).add ((cd056_01 h hh hh1).mul_const (x 11))).add ((cd056_01 h hh hh1).mul_const (x 13))).add ((cd056_11 h hh hh1).mul_const (x 21))).add ((cd056_13 h hh hh1).mul_const (x 24))).add ((cd056_12 h hh hh1).mul_const (x 42))

theorem dRow056_16 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 16)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 16) h :=
  (((((((cd056_09 h hh hh1).mul_const (x 2)).add ((cd056_03 h hh hh1).mul_const (x 6))).add ((cd056_06 h hh hh1).mul_const (x 12))).add ((cd056_10 h hh hh1).mul_const (x 20))).add ((cd056_11 h hh hh1).mul_const (x 22))).add ((cd056_13 h hh hh1).mul_const (x 25))).add ((cd056_12 h hh hh1).mul_const (x 43))

theorem dRow056_17 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 17)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 17) h :=
  (((((((cd056_07 h hh hh1).mul_const (x 1)).add ((cd056_02 h hh hh1).mul_const (x 3))).add ((cd056_06 h hh hh1).mul_const (x 9))).add ((cd056_08 h hh hh1).mul_const (x 19))).add ((cd056_11 h hh hh1).mul_const (x 23))).add ((cd056_13 h hh hh1).mul_const (x 26))).add ((cd056_12 h hh hh1).mul_const (x 44))

theorem dRow056_18 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 18)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 18) h :=
  (((((((cd056_04 h hh hh1).mul_const (x 0)).add ((cd056_02 h hh hh1).mul_const (x 4))).add ((cd056_02 h hh hh1).mul_const (x 8))).add ((cd056_06 h hh hh1).mul_const (x 10))).add ((cd056_01 h hh hh1).mul_const (x 14))).add ((cd056_00 h hh hh1).mul_const (x 39))).add ((cd056_13 h hh hh1).mul_const (x 45))

theorem dRow056_19 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 19)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 19) h :=
  (((((((cd056_04 h hh hh1).mul_const (x 1)).add ((cd056_03 h hh hh1).mul_const (x 3))).add ((cd056_01 h hh hh1).mul_const (x 9))).add ((cd056_08 h hh hh1).mul_const (x 17))).add ((cd056_09 h hh hh1).mul_const (x 23))).add ((cd056_00 h hh hh1).mul_const (x 40))).add ((cd056_13 h hh hh1).mul_const (x 46))

theorem dRow056_20 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 20)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 20) h :=
  (((((((cd056_04 h hh hh1).mul_const (x 2)).add ((cd056_03 h hh hh1).mul_const (x 6))).add ((cd056_06 h hh hh1).mul_const (x 12))).add ((cd056_10 h hh hh1).mul_const (x 16))).add ((cd056_07 h hh hh1).mul_const (x 22))).add ((cd056_00 h hh hh1).mul_const (x 41))).add ((cd056_13 h hh hh1).mul_const (x 47))

theorem dRow056_21 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 21)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 21) h :=
  ((((((((cd056_01 h hh hh1).mul_const (x 5)).add ((cd056_06 h hh hh1).mul_const (x 7))).add ((cd056_02 h hh hh1).mul_const (x 11))).add ((cd056_02 h hh hh1).mul_const (x 13))).add ((cd056_11 h hh hh1).mul_const (x 15))).add ((cd056_00 h hh hh1).mul_const (x 21))).add ((cd056_12 h hh hh1).mul_const (x 24))).add ((cd056_05 h hh hh1).mul_const (x 42))

theorem dRow056_22 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 22)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 22) h :=
  ((((((((cd056_10 h hh hh1).mul_const (x 2)).add ((cd056_01 h hh hh1).mul_const (x 6))).add ((cd056_03 h hh hh1).mul_const (x 12))).add ((cd056_11 h hh hh1).mul_const (x 16))).add ((cd056_07 h hh hh1).mul_const (x 20))).add ((cd056_00 h hh hh1).mul_const (x 22))).add ((cd056_12 h hh hh1).mul_const (x 25))).add ((cd056_05 h hh hh1).mul_const (x 43))

theorem dRow056_23 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 23)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 23) h :=
  ((((((((cd056_08 h hh hh1).mul_const (x 1)).add ((cd056_06 h hh hh1).mul_const (x 3))).add ((cd056_03 h hh hh1).mul_const (x 9))).add ((cd056_11 h hh hh1).mul_const (x 17))).add ((cd056_09 h hh hh1).mul_const (x 19))).add ((cd056_00 h hh hh1).mul_const (x 23))).add ((cd056_12 h hh hh1).mul_const (x 26))).add ((cd056_05 h hh hh1).mul_const (x 44))

theorem dRow056_24 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 24)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 24) h :=
  ((((((((cd056_13 h hh hh1).mul_const (x 15)).add ((cd056_12 h hh hh1).mul_const (x 21))).add ((cd056_00 h hh hh1).mul_const (x 24))).add ((cd056_01 h hh hh1).mul_const (x 28))).add ((cd056_01 h hh hh1).mul_const (x 32))).add ((cd056_02 h hh hh1).mul_const (x 34))).add ((cd056_03 h hh hh1).mul_const (x 38))).add ((cd056_04 h hh hh1).mul_const (x 42))

theorem dRow056_25 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 25)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 25) h :=
  ((((((((cd056_13 h hh hh1).mul_const (x 16)).add ((cd056_12 h hh hh1).mul_const (x 22))).add ((cd056_00 h hh hh1).mul_const (x 25))).add ((cd056_06 h hh hh1).mul_const (x 27))).add ((cd056_03 h hh hh1).mul_const (x 33))).add ((cd056_07 h hh hh1).mul_const (x 41))).add ((cd056_04 h hh hh1).mul_const (x 43))).add ((cd056_08 h hh hh1).mul_const (x 47))

theorem dRow056_26 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 26)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 26) h :=
  ((((((((cd056_13 h hh hh1).mul_const (x 17)).add ((cd056_12 h hh hh1).mul_const (x 23))).add ((cd056_00 h hh hh1).mul_const (x 26))).add ((cd056_06 h hh hh1).mul_const (x 30))).add ((cd056_02 h hh hh1).mul_const (x 36))).add ((cd056_09 h hh hh1).mul_const (x 40))).add ((cd056_04 h hh hh1).mul_const (x 44))).add ((cd056_10 h hh hh1).mul_const (x 46))

theorem dRow056_27 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 27)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 27) h :=
  (((((((cd056_00 h hh hh1).mul_const (x 6)).add ((cd056_05 h hh hh1).mul_const (x 12))).add ((cd056_06 h hh hh1).mul_const (x 25))).add ((cd056_11 h hh hh1).mul_const (x 33))).add ((cd056_02 h hh hh1).mul_const (x 41))).add ((cd056_03 h hh hh1).mul_const (x 43))).add ((cd056_06 h hh hh1).mul_const (x 47))

theorem dRow056_28 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 28)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 28) h :=
  (((((((cd056_00 h hh hh1).mul_const (x 7)).add ((cd056_05 h hh hh1).mul_const (x 13))).add ((cd056_01 h hh hh1).mul_const (x 24))).add ((cd056_14 h hh hh1).mul_const (x 32))).add ((cd056_11 h hh hh1).mul_const (x 34))).add ((cd056_15 h hh hh1).mul_const (x 38))).add ((cd056_02 h hh hh1).mul_const (x 42))

theorem dRow056_29 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 29)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 29) h :=
  (((((((cd056_00 h hh hh1).mul_const (x 8)).add ((cd056_05 h hh hh1).mul_const (x 14))).add ((cd056_16 h hh hh1).mul_const (x 31))).add ((cd056_11 h hh hh1).mul_const (x 35))).add ((cd056_17 h hh hh1).mul_const (x 37))).add ((cd056_03 h hh hh1).mul_const (x 39))).add ((cd056_01 h hh hh1).mul_const (x 45))

theorem dRow056_30 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 30)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 30) h :=
  (((((((cd056_12 h hh hh1).mul_const (x 3)).add ((cd056_05 h hh hh1).mul_const (x 9))).add ((cd056_06 h hh hh1).mul_const (x 26))).add ((cd056_04 h hh hh1).mul_const (x 36))).add ((cd056_03 h hh hh1).mul_const (x 40))).add ((cd056_03 h hh hh1).mul_const (x 44))).add ((cd056_01 h hh hh1).mul_const (x 46))

theorem dRow056_31 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 31)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 31) h :=
  (((((((cd056_12 h hh hh1).mul_const (x 4)).add ((cd056_05 h hh hh1).mul_const (x 10))).add ((cd056_16 h hh hh1).mul_const (x 29))).add ((cd056_15 h hh hh1).mul_const (x 35))).add ((cd056_04 h hh hh1).mul_const (x 37))).add ((cd056_02 h hh hh1).mul_const (x 39))).add ((cd056_06 h hh hh1).mul_const (x 45))

theorem dRow056_32 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 32)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 32) h :=
  (((((((cd056_12 h hh hh1).mul_const (x 5)).add ((cd056_05 h hh hh1).mul_const (x 11))).add ((cd056_01 h hh hh1).mul_const (x 24))).add ((cd056_14 h hh hh1).mul_const (x 28))).add ((cd056_17 h hh hh1).mul_const (x 34))).add ((cd056_04 h hh hh1).mul_const (x 38))).add ((cd056_02 h hh hh1).mul_const (x 42))

theorem dRow056_33 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 33)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 33) h :=
  ((((((((cd056_13 h hh hh1).mul_const (x 6)).add ((cd056_00 h hh hh1).mul_const (x 12))).add ((cd056_03 h hh hh1).mul_const (x 25))).add ((cd056_11 h hh hh1).mul_const (x 27))).add ((cd056_00 h hh hh1).mul_const (x 33))).add ((cd056_06 h hh hh1).mul_const (x 41))).add ((cd056_01 h hh hh1).mul_const (x 43))).add ((cd056_03 h hh hh1).mul_const (x 47))

theorem dRow056_34 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 34)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 34) h :=
  ((((((((cd056_13 h hh hh1).mul_const (x 7)).add ((cd056_00 h hh hh1).mul_const (x 13))).add ((cd056_02 h hh hh1).mul_const (x 24))).add ((cd056_11 h hh hh1).mul_const (x 28))).add ((cd056_17 h hh hh1).mul_const (x 32))).add ((cd056_00 h hh hh1).mul_const (x 34))).add ((cd056_14 h hh hh1).mul_const (x 38))).add ((cd056_06 h hh hh1).mul_const (x 42))

theorem dRow056_35 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 35)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 35) h :=
  ((((((((cd056_13 h hh hh1).mul_const (x 8)).add ((cd056_00 h hh hh1).mul_const (x 14))).add ((cd056_11 h hh hh1).mul_const (x 29))).add ((cd056_15 h hh hh1).mul_const (x 31))).add ((cd056_00 h hh hh1).mul_const (x 35))).add ((cd056_16 h hh hh1).mul_const (x 37))).add ((cd056_01 h hh hh1).mul_const (x 39))).add ((cd056_02 h hh hh1).mul_const (x 45))

theorem dRow056_36 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 36)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 36) h :=
  ((((((((cd056_13 h hh hh1).mul_const (x 3)).add ((cd056_12 h hh hh1).mul_const (x 9))).add ((cd056_02 h hh hh1).mul_const (x 26))).add ((cd056_04 h hh hh1).mul_const (x 30))).add ((cd056_00 h hh hh1).mul_const (x 36))).add ((cd056_06 h hh hh1).mul_const (x 40))).add ((cd056_06 h hh hh1).mul_const (x 44))).add ((cd056_03 h hh hh1).mul_const (x 46))

theorem dRow056_37 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 37)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 37) h :=
  ((((((((cd056_13 h hh hh1).mul_const (x 4)).add ((cd056_12 h hh hh1).mul_const (x 10))).add ((cd056_17 h hh hh1).mul_const (x 29))).add ((cd056_04 h hh hh1).mul_const (x 31))).add ((cd056_16 h hh hh1).mul_const (x 35))).add ((cd056_00 h hh hh1).mul_const (x 37))).add ((cd056_01 h hh hh1).mul_const (x 39))).add ((cd056_02 h hh hh1).mul_const (x 45))

theorem dRow056_38 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 38)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 38) h :=
  ((((((((cd056_13 h hh hh1).mul_const (x 5)).add ((cd056_12 h hh hh1).mul_const (x 11))).add ((cd056_03 h hh hh1).mul_const (x 24))).add ((cd056_15 h hh hh1).mul_const (x 28))).add ((cd056_04 h hh hh1).mul_const (x 32))).add ((cd056_14 h hh hh1).mul_const (x 34))).add ((cd056_00 h hh hh1).mul_const (x 38))).add ((cd056_01 h hh hh1).mul_const (x 42))

theorem dRow056_39 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 39)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 39) h :=
  (((((((cd056_05 h hh hh1).mul_const (x 0)).add ((cd056_00 h hh hh1).mul_const (x 18))).add ((cd056_03 h hh hh1).mul_const (x 29))).add ((cd056_02 h hh hh1).mul_const (x 31))).add ((cd056_01 h hh hh1).mul_const (x 35))).add ((cd056_01 h hh hh1).mul_const (x 37))).add ((cd056_11 h hh hh1).mul_const (x 45))

theorem dRow056_40 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 40)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 40) h :=
  (((((((cd056_05 h hh hh1).mul_const (x 1)).add ((cd056_00 h hh hh1).mul_const (x 19))).add ((cd056_09 h hh hh1).mul_const (x 26))).add ((cd056_03 h hh hh1).mul_const (x 30))).add ((cd056_06 h hh hh1).mul_const (x 36))).add ((cd056_10 h hh hh1).mul_const (x 44))).add ((cd056_11 h hh hh1).mul_const (x 46))

theorem dRow056_41 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 41)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 41) h :=
  (((((((cd056_05 h hh hh1).mul_const (x 2)).add ((cd056_00 h hh hh1).mul_const (x 20))).add ((cd056_07 h hh hh1).mul_const (x 25))).add ((cd056_02 h hh hh1).mul_const (x 27))).add ((cd056_06 h hh hh1).mul_const (x 33))).add ((cd056_08 h hh hh1).mul_const (x 43))).add ((cd056_11 h hh hh1).mul_const (x 47))

theorem dRow056_42 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 42)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 42) h :=
  (((((((cd056_12 h hh hh1).mul_const (x 15)).add ((cd056_05 h hh hh1).mul_const (x 21))).add ((cd056_04 h hh hh1).mul_const (x 24))).add ((cd056_02 h hh hh1).mul_const (x 28))).add ((cd056_02 h hh hh1).mul_const (x 32))).add ((cd056_06 h hh hh1).mul_const (x 34))).add ((cd056_01 h hh hh1).mul_const (x 38))

theorem dRow056_43 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 43)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 43) h :=
  (((((((cd056_12 h hh hh1).mul_const (x 16)).add ((cd056_05 h hh hh1).mul_const (x 22))).add ((cd056_04 h hh hh1).mul_const (x 25))).add ((cd056_03 h hh hh1).mul_const (x 27))).add ((cd056_01 h hh hh1).mul_const (x 33))).add ((cd056_08 h hh hh1).mul_const (x 41))).add ((cd056_09 h hh hh1).mul_const (x 47))

theorem dRow056_44 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 44)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 44) h :=
  (((((((cd056_12 h hh hh1).mul_const (x 17)).add ((cd056_05 h hh hh1).mul_const (x 23))).add ((cd056_04 h hh hh1).mul_const (x 26))).add ((cd056_03 h hh hh1).mul_const (x 30))).add ((cd056_06 h hh hh1).mul_const (x 36))).add ((cd056_10 h hh hh1).mul_const (x 40))).add ((cd056_07 h hh hh1).mul_const (x 46))

theorem dRow056_45 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 45)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 45) h :=
  ((((((((cd056_00 h hh hh1).mul_const (x 0)).add ((cd056_13 h hh hh1).mul_const (x 18))).add ((cd056_01 h hh hh1).mul_const (x 29))).add ((cd056_06 h hh hh1).mul_const (x 31))).add ((cd056_02 h hh hh1).mul_const (x 35))).add ((cd056_02 h hh hh1).mul_const (x 37))).add ((cd056_11 h hh hh1).mul_const (x 39))).add ((cd056_00 h hh hh1).mul_const (x 45))

theorem dRow056_46 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 46)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 46) h :=
  ((((((((cd056_00 h hh hh1).mul_const (x 1)).add ((cd056_13 h hh hh1).mul_const (x 19))).add ((cd056_10 h hh hh1).mul_const (x 26))).add ((cd056_01 h hh hh1).mul_const (x 30))).add ((cd056_03 h hh hh1).mul_const (x 36))).add ((cd056_11 h hh hh1).mul_const (x 40))).add ((cd056_07 h hh hh1).mul_const (x 44))).add ((cd056_00 h hh hh1).mul_const (x 46))

theorem dRow056_47 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (x : Fin 48 → ℝ) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x 47)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x 47) h :=
  ((((((((cd056_00 h hh hh1).mul_const (x 2)).add ((cd056_13 h hh hh1).mul_const (x 20))).add ((cd056_08 h hh hh1).mul_const (x 25))).add ((cd056_06 h hh hh1).mul_const (x 27))).add ((cd056_03 h hh hh1).mul_const (x 33))).add ((cd056_11 h hh hh1).mul_const (x 41))).add ((cd056_09 h hh hh1).mul_const (x 43))).add ((cd056_00 h hh hh1).mul_const (x 47))

/-- ACTUAL row derivative for every row, on the genuine interior domain. -/
theorem hasDerivAt_T1055_apply056 (h : ℝ) (hh : 0 < h) (hh1 : h < 1)
    (x : Fin 48 → ℝ) (a : Fin 48) :
    HasDerivAt (fun r : ℝ => T1055 r (Real.sqrt (1 - r ^ 2)) x a)
      (Td1055 h (Real.sqrt (1 - h ^ 2)) x a) h := by
  fin_cases a
  exacts [dRow056_0 h hh hh1 x, dRow056_1 h hh hh1 x, dRow056_2 h hh hh1 x, dRow056_3 h hh hh1 x, dRow056_4 h hh hh1 x, dRow056_5 h hh hh1 x, dRow056_6 h hh hh1 x, dRow056_7 h hh hh1 x, dRow056_8 h hh hh1 x, dRow056_9 h hh hh1 x, dRow056_10 h hh hh1 x, dRow056_11 h hh hh1 x, dRow056_12 h hh hh1 x, dRow056_13 h hh hh1 x, dRow056_14 h hh hh1 x, dRow056_15 h hh hh1 x, dRow056_16 h hh hh1 x, dRow056_17 h hh hh1 x, dRow056_18 h hh hh1 x, dRow056_19 h hh hh1 x, dRow056_20 h hh hh1 x, dRow056_21 h hh hh1 x, dRow056_22 h hh hh1 x, dRow056_23 h hh hh1 x, dRow056_24 h hh hh1 x, dRow056_25 h hh hh1 x, dRow056_26 h hh hh1 x, dRow056_27 h hh hh1 x, dRow056_28 h hh hh1 x, dRow056_29 h hh hh1 x, dRow056_30 h hh hh1 x, dRow056_31 h hh hh1 x, dRow056_32 h hh hh1 x, dRow056_33 h hh hh1 x, dRow056_34 h hh hh1 x, dRow056_35 h hh hh1 x, dRow056_36 h hh hh1 x, dRow056_37 h hh hh1 x, dRow056_38 h hh hh1 x, dRow056_39 h hh hh1 x, dRow056_40 h hh hh1 x, dRow056_41 h hh hh1 x, dRow056_42 h hh hh1 x, dRow056_43 h hh hh1 x, dRow056_44 h hh hh1 x, dRow056_45 h hh hh1 x, dRow056_46 h hh hh1 x, dRow056_47 h hh hh1 x]

/-- ACTUAL entrywise derivative, all 2304 entries, by instantiating the row
lemma at the coordinate vectors.  No entry enumeration. -/
theorem hasDerivAt_T1e056 (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (a b : Fin 48) :
    HasDerivAt (fun r : ℝ => T1e056 r (Real.sqrt (1 - r ^ 2)) a b)
      (Td1e056 h (Real.sqrt (1 - h ^ 2)) a b) h :=
  hasDerivAt_T1055_apply056 h hh hh1 (e056 b) a

/-! ### Action-to-entry bridge for `T1055` -/

theorem toEntryT1_0 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 0 = ∑ b : Fin 48, T1e056 h s 0 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_1 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 1 = ∑ b : Fin 48, T1e056 h s 1 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_2 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 2 = ∑ b : Fin 48, T1e056 h s 2 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_3 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 3 = ∑ b : Fin 48, T1e056 h s 3 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_4 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 4 = ∑ b : Fin 48, T1e056 h s 4 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_5 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 5 = ∑ b : Fin 48, T1e056 h s 5 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_6 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 6 = ∑ b : Fin 48, T1e056 h s 6 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_7 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 7 = ∑ b : Fin 48, T1e056 h s 7 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_8 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 8 = ∑ b : Fin 48, T1e056 h s 8 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_9 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 9 = ∑ b : Fin 48, T1e056 h s 9 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_10 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 10 = ∑ b : Fin 48, T1e056 h s 10 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_11 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 11 = ∑ b : Fin 48, T1e056 h s 11 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_12 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 12 = ∑ b : Fin 48, T1e056 h s 12 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_13 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 13 = ∑ b : Fin 48, T1e056 h s 13 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_14 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 14 = ∑ b : Fin 48, T1e056 h s 14 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_15 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 15 = ∑ b : Fin 48, T1e056 h s 15 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_16 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 16 = ∑ b : Fin 48, T1e056 h s 16 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_17 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 17 = ∑ b : Fin 48, T1e056 h s 17 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_18 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 18 = ∑ b : Fin 48, T1e056 h s 18 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_19 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 19 = ∑ b : Fin 48, T1e056 h s 19 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_20 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 20 = ∑ b : Fin 48, T1e056 h s 20 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_21 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 21 = ∑ b : Fin 48, T1e056 h s 21 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_22 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 22 = ∑ b : Fin 48, T1e056 h s 22 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_23 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 23 = ∑ b : Fin 48, T1e056 h s 23 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_24 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 24 = ∑ b : Fin 48, T1e056 h s 24 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_25 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 25 = ∑ b : Fin 48, T1e056 h s 25 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_26 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 26 = ∑ b : Fin 48, T1e056 h s 26 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_27 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 27 = ∑ b : Fin 48, T1e056 h s 27 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_28 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 28 = ∑ b : Fin 48, T1e056 h s 28 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_29 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 29 = ∑ b : Fin 48, T1e056 h s 29 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_30 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 30 = ∑ b : Fin 48, T1e056 h s 30 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_31 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 31 = ∑ b : Fin 48, T1e056 h s 31 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_32 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 32 = ∑ b : Fin 48, T1e056 h s 32 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_33 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 33 = ∑ b : Fin 48, T1e056 h s 33 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_34 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 34 = ∑ b : Fin 48, T1e056 h s 34 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_35 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 35 = ∑ b : Fin 48, T1e056 h s 35 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_36 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 36 = ∑ b : Fin 48, T1e056 h s 36 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_37 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 37 = ∑ b : Fin 48, T1e056 h s 37 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_38 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 38 = ∑ b : Fin 48, T1e056 h s 38 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_39 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 39 = ∑ b : Fin 48, T1e056 h s 39 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_40 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 40 = ∑ b : Fin 48, T1e056 h s 40 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_41 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 41 = ∑ b : Fin 48, T1e056 h s 41 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_42 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 42 = ∑ b : Fin 48, T1e056 h s 42 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_43 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 43 = ∑ b : Fin 48, T1e056 h s 43 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_44 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 44 = ∑ b : Fin 48, T1e056 h s 44 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_45 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 45 = ∑ b : Fin 48, T1e056 h s 45 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_46 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 46 = ∑ b : Fin 48, T1e056 h s 46 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryT1_47 (h s : ℝ) (x : Fin 48 → ℝ) :
    T1055 h s x 47 = ∑ b : Fin 48, T1e056 h s 47 b * x b := by
  first
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [T1e056, e056, T1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

/-- Action-to-entry for `T1055`: the action is the matrix action of its own entry family. -/
theorem toEntryT1 (h s : ℝ) (x : Fin 48 → ℝ) (a : Fin 48) :
    T1055 h s x a = ∑ b : Fin 48, T1e056 h s a b * x b := by
  fin_cases a
  exacts [toEntryT1_0 h s x, toEntryT1_1 h s x, toEntryT1_2 h s x, toEntryT1_3 h s x, toEntryT1_4 h s x, toEntryT1_5 h s x, toEntryT1_6 h s x, toEntryT1_7 h s x, toEntryT1_8 h s x, toEntryT1_9 h s x, toEntryT1_10 h s x, toEntryT1_11 h s x, toEntryT1_12 h s x, toEntryT1_13 h s x, toEntryT1_14 h s x, toEntryT1_15 h s x, toEntryT1_16 h s x, toEntryT1_17 h s x, toEntryT1_18 h s x, toEntryT1_19 h s x, toEntryT1_20 h s x, toEntryT1_21 h s x, toEntryT1_22 h s x, toEntryT1_23 h s x, toEntryT1_24 h s x, toEntryT1_25 h s x, toEntryT1_26 h s x, toEntryT1_27 h s x, toEntryT1_28 h s x, toEntryT1_29 h s x, toEntryT1_30 h s x, toEntryT1_31 h s x, toEntryT1_32 h s x, toEntryT1_33 h s x, toEntryT1_34 h s x, toEntryT1_35 h s x, toEntryT1_36 h s x, toEntryT1_37 h s x, toEntryT1_38 h s x, toEntryT1_39 h s x, toEntryT1_40 h s x, toEntryT1_41 h s x, toEntryT1_42 h s x, toEntryT1_43 h s x, toEntryT1_44 h s x, toEntryT1_45 h s x, toEntryT1_46 h s x, toEntryT1_47 h s x]

/-! ### Action-to-entry bridge for `Td1055` -/

theorem toEntryTd_0 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 0 = ∑ b : Fin 48, Td1e056 h s 0 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_1 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 1 = ∑ b : Fin 48, Td1e056 h s 1 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_2 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 2 = ∑ b : Fin 48, Td1e056 h s 2 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_3 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 3 = ∑ b : Fin 48, Td1e056 h s 3 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_4 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 4 = ∑ b : Fin 48, Td1e056 h s 4 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_5 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 5 = ∑ b : Fin 48, Td1e056 h s 5 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_6 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 6 = ∑ b : Fin 48, Td1e056 h s 6 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_7 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 7 = ∑ b : Fin 48, Td1e056 h s 7 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_8 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 8 = ∑ b : Fin 48, Td1e056 h s 8 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_9 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 9 = ∑ b : Fin 48, Td1e056 h s 9 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_10 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 10 = ∑ b : Fin 48, Td1e056 h s 10 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_11 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 11 = ∑ b : Fin 48, Td1e056 h s 11 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_12 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 12 = ∑ b : Fin 48, Td1e056 h s 12 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_13 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 13 = ∑ b : Fin 48, Td1e056 h s 13 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_14 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 14 = ∑ b : Fin 48, Td1e056 h s 14 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_15 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 15 = ∑ b : Fin 48, Td1e056 h s 15 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_16 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 16 = ∑ b : Fin 48, Td1e056 h s 16 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_17 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 17 = ∑ b : Fin 48, Td1e056 h s 17 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_18 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 18 = ∑ b : Fin 48, Td1e056 h s 18 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_19 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 19 = ∑ b : Fin 48, Td1e056 h s 19 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_20 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 20 = ∑ b : Fin 48, Td1e056 h s 20 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_21 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 21 = ∑ b : Fin 48, Td1e056 h s 21 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_22 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 22 = ∑ b : Fin 48, Td1e056 h s 22 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_23 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 23 = ∑ b : Fin 48, Td1e056 h s 23 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_24 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 24 = ∑ b : Fin 48, Td1e056 h s 24 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_25 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 25 = ∑ b : Fin 48, Td1e056 h s 25 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_26 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 26 = ∑ b : Fin 48, Td1e056 h s 26 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_27 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 27 = ∑ b : Fin 48, Td1e056 h s 27 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_28 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 28 = ∑ b : Fin 48, Td1e056 h s 28 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_29 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 29 = ∑ b : Fin 48, Td1e056 h s 29 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_30 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 30 = ∑ b : Fin 48, Td1e056 h s 30 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_31 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 31 = ∑ b : Fin 48, Td1e056 h s 31 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_32 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 32 = ∑ b : Fin 48, Td1e056 h s 32 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_33 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 33 = ∑ b : Fin 48, Td1e056 h s 33 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_34 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 34 = ∑ b : Fin 48, Td1e056 h s 34 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_35 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 35 = ∑ b : Fin 48, Td1e056 h s 35 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_36 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 36 = ∑ b : Fin 48, Td1e056 h s 36 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_37 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 37 = ∑ b : Fin 48, Td1e056 h s 37 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_38 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 38 = ∑ b : Fin 48, Td1e056 h s 38 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_39 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 39 = ∑ b : Fin 48, Td1e056 h s 39 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_40 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 40 = ∑ b : Fin 48, Td1e056 h s 40 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_41 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 41 = ∑ b : Fin 48, Td1e056 h s 41 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_42 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 42 = ∑ b : Fin 48, Td1e056 h s 42 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_43 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 43 = ∑ b : Fin 48, Td1e056 h s 43 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_44 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 44 = ∑ b : Fin 48, Td1e056 h s 44 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_45 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 45 = ∑ b : Fin 48, Td1e056 h s 45 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_46 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 46 = ∑ b : Fin 48, Td1e056 h s 46 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

theorem toEntryTd_47 (h s : ℝ) (x : Fin 48 → ℝ) :
    Td1055 h s x 47 = ∑ b : Fin 48, Td1e056 h s 47 b * x b := by
  first
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
    | (simp only [Td1e056, e056, Td1055, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring)

/-- Action-to-entry for `Td1055`: the action is the matrix action of its own entry family. -/
theorem toEntryTd (h s : ℝ) (x : Fin 48 → ℝ) (a : Fin 48) :
    Td1055 h s x a = ∑ b : Fin 48, Td1e056 h s a b * x b := by
  fin_cases a
  exacts [toEntryTd_0 h s x, toEntryTd_1 h s x, toEntryTd_2 h s x, toEntryTd_3 h s x, toEntryTd_4 h s x, toEntryTd_5 h s x, toEntryTd_6 h s x, toEntryTd_7 h s x, toEntryTd_8 h s x, toEntryTd_9 h s x, toEntryTd_10 h s x, toEntryTd_11 h s x, toEntryTd_12 h s x, toEntryTd_13 h s x, toEntryTd_14 h s x, toEntryTd_15 h s x, toEntryTd_16 h s x, toEntryTd_17 h s x, toEntryTd_18 h s x, toEntryTd_19 h s x, toEntryTd_20 h s x, toEntryTd_21 h s x, toEntryTd_22 h s x, toEntryTd_23 h s x, toEntryTd_24 h s x, toEntryTd_25 h s x, toEntryTd_26 h s x, toEntryTd_27 h s x, toEntryTd_28 h s x, toEntryTd_29 h s x, toEntryTd_30 h s x, toEntryTd_31 h s x, toEntryTd_32 h s x, toEntryTd_33 h s x, toEntryTd_34 h s x, toEntryTd_35 h s x, toEntryTd_36 h s x, toEntryTd_37 h s x, toEntryTd_38 h s x, toEntryTd_39 h s x, toEntryTd_40 h s x, toEntryTd_41 h s x, toEntryTd_42 h s x, toEntryTd_43 h s x, toEntryTd_44 h s x, toEntryTd_45 h s x, toEntryTd_46 h s x, toEntryTd_47 h s x]

/-! ### Bridges to the accepted entry-form quadratic pairing -/

theorem pair_bridge056 (h s : ℝ) (y x : Fin 48 → ℝ) :
    pair055 y (T1055 h s x) = quadE055 (T1e056 h s) y x := by
  simp only [pair055, quadE055]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [toEntryT1 h s x a, Finset.mul_sum]

theorem pair_bridgeD056 (h s : ℝ) (y x : Fin 48 → ℝ) :
    pair055 y (Td1055 h s x) = quadE055 (Td1e056 h s) y x := by
  simp only [pair055, quadE055]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [toEntryTd h s x a, Finset.mul_sum]

theorem quad_bridge056 (h s : ℝ) (x : Fin 48 → ℝ) :
    quad055 (T1055 h s) x = quadE055 (T1e056 h s) x x :=
  pair_bridge056 h s x x

theorem quad_bridgeD056 (h s : ℝ) (x : Fin 48 → ℝ) :
    quad055 (Td1055 h s) x = quadE055 (Td1e056 h s) x x :=
  pair_bridgeD056 h s x x

/-- CONDITIONAL assembly.  This is NOT the unconditional target: the actual
symmetry of the entry family is carried as the explicit hypothesis `hsym` and is
NOT proved in this file.  Everything else -- the coefficient derivative, the
curve derivative `s' = -h/s`, the action-to-entry bridge for both `T1055` and
`Td1055` -- is proved above from the accepted data module. -/
theorem boundary_derivative_actual056_of_symm
    (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (w wd : ℝ → Fin 48 → ℝ)
    (hw : ∀ a, HasDerivAt (fun r => w r a) (wd h a) h)
    (hsym : ∀ a b, T1e056 h (Real.sqrt (1 - h ^ 2)) a b
      = T1e056 h (Real.sqrt (1 - h ^ 2)) b a) :
    HasDerivAt (fun t => quad055 (T1055 t (Real.sqrt (1 - t ^ 2))) (w t))
      (quad055 (Td1055 h (Real.sqrt (1 - h ^ 2))) (w h)
        + 2 * pair055 (wd h) (T1055 h (Real.sqrt (1 - h ^ 2)) (w h))) h := by
  have key := hasDerivAt_quadE055
      (fun r => T1e056 r (Real.sqrt (1 - r ^ 2)))
      (fun r => Td1e056 r (Real.sqrt (1 - r ^ 2))) w wd h
      (fun a b => hasDerivAt_T1e056 h hh hh1 a b) hw hsym
  have hfun : (fun r : ℝ => quadE055 (T1e056 r (Real.sqrt (1 - r ^ 2))) (w r) (w r))
      = fun t : ℝ => quad055 (T1055 t (Real.sqrt (1 - t ^ 2))) (w t) := by
    funext t
    exact (quad_bridge056 _ _ _).symm
  rw [hfun, ← quad_bridgeD056, ← pair_bridge056] at key
  exact key

/-- L-DENSITY-DERIV-ACTUAL, unconditional on the accepted interior domain
`0 < h < 1`: the actual boundary quadratic form of the accepted matrix `T1055`,
along the actual curve `s(t) = √(1-t²)`, has the actual derivative built from
the accepted coefficient-derivative matrix `Td1055` and the genuine curve
derivative `wd`.  No assumed matrix derivative, no assumed symmetry, no assumed
action-to-entry bridge, no replacement derivative field. -/
theorem boundary_derivative_actual056
    (h : ℝ) (hh : 0 < h) (hh1 : h < 1) (w wd : ℝ → Fin 48 → ℝ)
    (hw : ∀ a, HasDerivAt (fun r => w r a) (wd h a) h) :
    HasDerivAt (fun t => quad055 (T1055 t (Real.sqrt (1 - t ^ 2))) (w t))
      (quad055 (Td1055 h (Real.sqrt (1 - h ^ 2))) (w h)
        + 2 * pair055 (wd h) (T1055 h (Real.sqrt (1 - h ^ 2)) (w h))) h :=
  boundary_derivative_actual056_of_symm h hh hh1 w wd hw
    (fun a b => T1e_symm056 h (Real.sqrt (1 - h ^ 2)) a b)

end KWDensity056

/-
Packet 056 -- FROZEN BLOCK INTERFACE for the coordinate-component decomposition.

`work/auto-kw-angular-review-055/provenance-review.json` records, by exact
arithmetic, that the 48 real slots split into four twelve-element components

  C1 = [0,4,8,10,14,18,29,31,35,37,39,45]
  C2 = [1,3,9,17,19,23,26,30,36,40,44,46]
  C3 = [2,6,12,16,20,22,25,27,33,41,43,47]
  C4 = [5,7,11,13,15,21,24,28,32,34,38,42]

Slots 0..23 are the `u` half and 24..47 the `v` half of `cat055`, so C1 keeps
`u` coordinates {0,4,8,10,14,18} and `v` coordinates {5,7,11,13,15,21}.

This module only FREEZES the masking maps and their extraction / concatenation
equations.  It proves no density identity, and the component partition is
planning evidence (exact Python), never a Lean decomposition theorem: nothing
below asserts that the four masked identities reassemble into the full one.
-/
import ModeOneData055

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWDensity056

open KWDensity055

/-- Keep the C1 `u`-coordinates {0,4,8,10,14,18}, zero the other eighteen. -/
noncomputable def maskU1056 (x : Fin 24 → ℝ) : Fin 24 → ℝ := fun i =>
  match (i : ℕ) with
  | 0 => x 0
  | 4 => x 4
  | 8 => x 8
  | 10 => x 10
  | 14 => x 14
  | 18 => x 18
  | _ => 0

/-- Keep the C1 `v`-coordinates {5,7,11,13,15,21}, zero the other eighteen. -/
noncomputable def maskV1056 (x : Fin 24 → ℝ) : Fin 24 → ℝ := fun i =>
  match (i : ℕ) with
  | 5 => x 5
  | 7 => x 7
  | 11 => x 11
  | 13 => x 13
  | 15 => x 15
  | 21 => x 21
  | _ => 0

/-! ### Frozen extraction equations (all `rfl`) -/

theorem maskU1056_keep056 (x : Fin 24 → ℝ) :
    maskU1056 x 0 = x 0 ∧ maskU1056 x 4 = x 4 ∧ maskU1056 x 8 = x 8 ∧
    maskU1056 x 10 = x 10 ∧ maskU1056 x 14 = x 14 ∧ maskU1056 x 18 = x 18 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem maskV1056_keep056 (x : Fin 24 → ℝ) :
    maskV1056 x 5 = x 5 ∧ maskV1056 x 7 = x 7 ∧ maskV1056 x 11 = x 11 ∧
    maskV1056 x 13 = x 13 ∧ maskV1056 x 15 = x 15 ∧ maskV1056 x 21 = x 21 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem maskU1056_zero056 (x : Fin 24 → ℝ) :
    maskU1056 x 1 = 0 ∧ maskU1056 x 2 = 0 ∧ maskU1056 x 3 = 0 ∧ maskU1056 x 5 = 0 ∧
    maskU1056 x 6 = 0 ∧ maskU1056 x 7 = 0 ∧ maskU1056 x 9 = 0 ∧ maskU1056 x 11 = 0 ∧
    maskU1056 x 12 = 0 ∧ maskU1056 x 13 = 0 ∧ maskU1056 x 15 = 0 ∧ maskU1056 x 16 = 0 ∧
    maskU1056 x 17 = 0 ∧ maskU1056 x 19 = 0 ∧ maskU1056 x 20 = 0 ∧ maskU1056 x 21 = 0 ∧
    maskU1056 x 22 = 0 ∧ maskU1056 x 23 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem maskV1056_zero056 (x : Fin 24 → ℝ) :
    maskV1056 x 0 = 0 ∧ maskV1056 x 1 = 0 ∧ maskV1056 x 2 = 0 ∧ maskV1056 x 3 = 0 ∧
    maskV1056 x 4 = 0 ∧ maskV1056 x 6 = 0 ∧ maskV1056 x 8 = 0 ∧ maskV1056 x 9 = 0 ∧
    maskV1056 x 10 = 0 ∧ maskV1056 x 12 = 0 ∧ maskV1056 x 14 = 0 ∧ maskV1056 x 16 = 0 ∧
    maskV1056 x 17 = 0 ∧ maskV1056 x 18 = 0 ∧ maskV1056 x 19 = 0 ∧ maskV1056 x 20 = 0 ∧
    maskV1056 x 22 = 0 ∧ maskV1056 x 23 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Frozen `Fin 48` concatenation equation: the C1-masked pair, read through
`cat055`, is exactly the twelve retained coordinates in their C1 slots. -/
theorem cat_maskC1056 (u v : Fin 24 → ℝ) :
    cat055 (maskU1056 u) (maskV1056 v)
      = fun a : Fin 48 => match (a : ℕ) with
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
        | _ => 0 := by
  funext a
  fin_cases a <;> rfl

end KWDensity056

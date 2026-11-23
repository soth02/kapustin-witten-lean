/-
Packet 062 frozen data module (parent-owned, frozen before helper dispatch).
Literal column table of the pinned accepted congruence (channel052.cols48, original slot i of
column j), squared column norms, the two coordinate maps, the ordered 14-block partition of the
TRANSFORMED index, the mask, the (non-symmetrised) residual pairing and its transformed matrix.
Also: rfl column lemmas, sparse slot lemmas for the coordinate map, and literal projector slot
lemmas of accepted054 (kernel-checked data).  No new axiom, no `private`, no sorry.
-/
import CompactData061
import Rows057

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWMatrix062

open KWCompact061 KWDensity055 KWDensity057 KWProjector054 KWPicone053

/-- Column `j` of the pinned table as an original-coordinate vector: `column062 j i = C i j`. -/
noncomputable def column062 (j : Fin 48) : Fin 48 → ℝ := fun i =>
  match (j : ℕ) with
  | 0 => if i = (0 : Fin 48) then (1 : ℝ) else 0
  | 1 => if i = (21 : Fin 48) then (1 : ℝ) else 0
  | 2 => if i = (3 : Fin 48) then (1 : ℝ) else 0
  | 3 => if i = (9 : Fin 48) then (1 : ℝ) else 0
  | 4 => if i = (6 : Fin 48) then (1 : ℝ) else 0
  | 5 => if i = (12 : Fin 48) then (1 : ℝ) else 0
  | 6 => if i = (18 : Fin 48) then (1 : ℝ) else 0
  | 7 => if i = (15 : Fin 48) then (1 : ℝ) else 0
  | 8 => if i = (1 : Fin 48) then (1 : ℝ) else (if i = (23 : Fin 48) then (1 : ℝ) else 0)
  | 9 => if i = (1 : Fin 48) then (1 : ℝ) else (if i = (23 : Fin 48) then (-1 : ℝ) else 0)
  | 10 => if i = (2 : Fin 48) then (1 : ℝ) else (if i = (22 : Fin 48) then (1 : ℝ) else 0)
  | 11 => if i = (2 : Fin 48) then (1 : ℝ) else (if i = (22 : Fin 48) then (-1 : ℝ) else 0)
  | 12 => if i = (17 : Fin 48) then (1 : ℝ) else (if i = (19 : Fin 48) then (-1 : ℝ) else 0)
  | 13 => if i = (17 : Fin 48) then (1 : ℝ) else (if i = (19 : Fin 48) then (1 : ℝ) else 0)
  | 14 => if i = (16 : Fin 48) then (1 : ℝ) else (if i = (20 : Fin 48) then (1 : ℝ) else 0)
  | 15 => if i = (16 : Fin 48) then (1 : ℝ) else (if i = (20 : Fin 48) then (-1 : ℝ) else 0)
  | 16 => if i = (4 : Fin 48) then (1 : ℝ) else (if i = (8 : Fin 48) then (1 : ℝ) else 0)
  | 17 => if i = (4 : Fin 48) then (1 : ℝ) else (if i = (8 : Fin 48) then (-1 : ℝ) else 0)
  | 18 => if i = (10 : Fin 48) then (1 : ℝ) else (if i = (14 : Fin 48) then (-1 : ℝ) else 0)
  | 19 => if i = (10 : Fin 48) then (1 : ℝ) else (if i = (14 : Fin 48) then (1 : ℝ) else 0)
  | 20 => if i = (5 : Fin 48) then (1 : ℝ) else (if i = (7 : Fin 48) then (-1 : ℝ) else 0)
  | 21 => if i = (5 : Fin 48) then (1 : ℝ) else (if i = (7 : Fin 48) then (1 : ℝ) else 0)
  | 22 => if i = (11 : Fin 48) then (1 : ℝ) else (if i = (13 : Fin 48) then (1 : ℝ) else 0)
  | 23 => if i = (11 : Fin 48) then (1 : ℝ) else (if i = (13 : Fin 48) then (-1 : ℝ) else 0)
  | 24 => if i = (24 : Fin 48) then (1 : ℝ) else 0
  | 25 => if i = (45 : Fin 48) then (1 : ℝ) else 0
  | 26 => if i = (27 : Fin 48) then (1 : ℝ) else 0
  | 27 => if i = (33 : Fin 48) then (1 : ℝ) else 0
  | 28 => if i = (30 : Fin 48) then (1 : ℝ) else 0
  | 29 => if i = (36 : Fin 48) then (1 : ℝ) else 0
  | 30 => if i = (42 : Fin 48) then (1 : ℝ) else 0
  | 31 => if i = (39 : Fin 48) then (1 : ℝ) else 0
  | 32 => if i = (25 : Fin 48) then (1 : ℝ) else (if i = (47 : Fin 48) then (1 : ℝ) else 0)
  | 33 => if i = (25 : Fin 48) then (1 : ℝ) else (if i = (47 : Fin 48) then (-1 : ℝ) else 0)
  | 34 => if i = (26 : Fin 48) then (1 : ℝ) else (if i = (46 : Fin 48) then (1 : ℝ) else 0)
  | 35 => if i = (26 : Fin 48) then (1 : ℝ) else (if i = (46 : Fin 48) then (-1 : ℝ) else 0)
  | 36 => if i = (41 : Fin 48) then (1 : ℝ) else (if i = (43 : Fin 48) then (-1 : ℝ) else 0)
  | 37 => if i = (41 : Fin 48) then (1 : ℝ) else (if i = (43 : Fin 48) then (1 : ℝ) else 0)
  | 38 => if i = (40 : Fin 48) then (1 : ℝ) else (if i = (44 : Fin 48) then (1 : ℝ) else 0)
  | 39 => if i = (40 : Fin 48) then (1 : ℝ) else (if i = (44 : Fin 48) then (-1 : ℝ) else 0)
  | 40 => if i = (28 : Fin 48) then (1 : ℝ) else (if i = (32 : Fin 48) then (1 : ℝ) else 0)
  | 41 => if i = (28 : Fin 48) then (1 : ℝ) else (if i = (32 : Fin 48) then (-1 : ℝ) else 0)
  | 42 => if i = (34 : Fin 48) then (1 : ℝ) else (if i = (38 : Fin 48) then (-1 : ℝ) else 0)
  | 43 => if i = (34 : Fin 48) then (1 : ℝ) else (if i = (38 : Fin 48) then (1 : ℝ) else 0)
  | 44 => if i = (29 : Fin 48) then (1 : ℝ) else (if i = (31 : Fin 48) then (-1 : ℝ) else 0)
  | 45 => if i = (29 : Fin 48) then (1 : ℝ) else (if i = (31 : Fin 48) then (1 : ℝ) else 0)
  | 46 => if i = (35 : Fin 48) then (1 : ℝ) else (if i = (37 : Fin 48) then (1 : ℝ) else 0)
  | 47 => if i = (35 : Fin 48) then (1 : ℝ) else (if i = (37 : Fin 48) then (-1 : ℝ) else 0)
  | _ => 0

/-- Squared column norm `g j` (literal; `{1,2}`). -/
noncomputable def gram062 (j : Fin 48) : ℝ :=
  match (j : ℕ) with
  | 0 => (1 : ℝ)
  | 1 => (1 : ℝ)
  | 2 => (1 : ℝ)
  | 3 => (1 : ℝ)
  | 4 => (1 : ℝ)
  | 5 => (1 : ℝ)
  | 6 => (1 : ℝ)
  | 7 => (1 : ℝ)
  | 8 => (2 : ℝ)
  | 9 => (2 : ℝ)
  | 10 => (2 : ℝ)
  | 11 => (2 : ℝ)
  | 12 => (2 : ℝ)
  | 13 => (2 : ℝ)
  | 14 => (2 : ℝ)
  | 15 => (2 : ℝ)
  | 16 => (2 : ℝ)
  | 17 => (2 : ℝ)
  | 18 => (2 : ℝ)
  | 19 => (2 : ℝ)
  | 20 => (2 : ℝ)
  | 21 => (2 : ℝ)
  | 22 => (2 : ℝ)
  | 23 => (2 : ℝ)
  | 24 => (1 : ℝ)
  | 25 => (1 : ℝ)
  | 26 => (1 : ℝ)
  | 27 => (1 : ℝ)
  | 28 => (1 : ℝ)
  | 29 => (1 : ℝ)
  | 30 => (1 : ℝ)
  | 31 => (1 : ℝ)
  | 32 => (2 : ℝ)
  | 33 => (2 : ℝ)
  | 34 => (2 : ℝ)
  | 35 => (2 : ℝ)
  | 36 => (2 : ℝ)
  | 37 => (2 : ℝ)
  | 38 => (2 : ℝ)
  | 39 => (2 : ℝ)
  | 40 => (2 : ℝ)
  | 41 => (2 : ℝ)
  | 42 => (2 : ℝ)
  | 43 => (2 : ℝ)
  | 44 => (2 : ℝ)
  | 45 => (2 : ℝ)
  | 46 => (2 : ℝ)
  | 47 => (2 : ℝ)
  | _ => 1

/-- Ordered block of a TRANSFORMED index (fixed partition of the plan). -/
noncomputable def blockOf062 (j : Fin 48) : Fin 14 :=
  match (j : ℕ) with
  | 0 => 6
  | 1 => 7
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 8
  | 9 => 9
  | 10 => 10
  | 11 => 11
  | 12 => 0
  | 13 => 12
  | 14 => 1
  | 15 => 13
  | 16 => 2
  | 17 => 4
  | 18 => 2
  | 19 => 4
  | 20 => 3
  | 21 => 5
  | 22 => 3
  | 23 => 5
  | 24 => 7
  | 25 => 6
  | 26 => 1
  | 27 => 1
  | 28 => 0
  | 29 => 0
  | 30 => 3
  | 31 => 2
  | 32 => 11
  | 33 => 10
  | 34 => 9
  | 35 => 8
  | 36 => 1
  | 37 => 13
  | 38 => 0
  | 39 => 12
  | 40 => 3
  | 41 => 5
  | 42 => 3
  | 43 => 5
  | 44 => 2
  | 45 => 4
  | 46 => 2
  | 47 => 4
  | _ => 0

/-- The listed transformed coordinates of block `b`, as a finset. -/
noncomputable def blockSet062 (b : Fin 14) : Finset (Fin 48) :=
  match (b : ℕ) with
  | 0 => {2, 3, 12, 28, 29, 38}
  | 1 => {4, 5, 14, 26, 27, 36}
  | 2 => {6, 16, 18, 31, 44, 46}
  | 3 => {7, 20, 22, 30, 40, 42}
  | 4 => {17, 19, 45, 47}
  | 5 => {21, 23, 41, 43}
  | 6 => {0, 25}
  | 7 => {1, 24}
  | 8 => {8, 35}
  | 9 => {9, 34}
  | 10 => {10, 33}
  | 11 => {11, 32}
  | 12 => {13, 39}
  | 13 => {15, 37}
  | _ => ∅

/-- `toOriginal062 y i = ∑ j, C i j * y j`. -/
noncomputable def toOriginal062 (y : Fin 48 → ℝ) : Fin 48 → ℝ := fun i => ∑ j : Fin 48, column062 j i * y j

/-- `toCoordinates062 x j = (∑ i, C i j * x i) / g j`. -/
noncomputable def toCoordinates062 (x : Fin 48 → ℝ) : Fin 48 → ℝ :=
  fun j => (∑ i : Fin 48, column062 j i * x i) / gram062 j

/-- Keep exactly the transformed coordinates of block `b`. -/
noncomputable def mask062 (b : Fin 14) (y : Fin 48 → ℝ) : Fin 48 → ℝ :=
  fun j => if blockOf062 j = b then y j else 0

/-- The (non-symmetrised) residual pairing whose diagonal is `residualForm061`. -/
noncomputable def residualPair062 (h : ℝ) (x z : Fin 48 → ℝ) : ℝ :=
  ∑ i : Fin 48, x i * V1055 h (sCurve061 h) z i
    + ∑ k : Fin 3, lambda053 ((k : ℕ) : ℝ) h * ∑ i : Fin 48, project054 k x i * project054 k z i

/-- Transformed matrix entry `K_{ij} = residualPair062 h (column i) (column j)`. -/
noncomputable def Kentry062 (h : ℝ) (i j : Fin 48) : ℝ := residualPair062 h (column062 i) (column062 j)

/-- The residual form is the diagonal of the pairing (definitional). -/
theorem residualForm_eq_pair062 (h : ℝ) (x : Fin 48 → ℝ) :
    residualForm061 h x = residualPair062 h x x := by
  simp only [residualForm061, residualPair062, quad055, sqNorm054, sq]

/-! ### rfl column lemmas -/
theorem column062_0 : column062 0 = fun i => if i = (0 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_1 : column062 1 = fun i => if i = (21 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_2 : column062 2 = fun i => if i = (3 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_3 : column062 3 = fun i => if i = (9 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_4 : column062 4 = fun i => if i = (6 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_5 : column062 5 = fun i => if i = (12 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_6 : column062 6 = fun i => if i = (18 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_7 : column062 7 = fun i => if i = (15 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_8 : column062 8 = fun i => if i = (1 : Fin 48) then (1 : ℝ) else (if i = (23 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_9 : column062 9 = fun i => if i = (1 : Fin 48) then (1 : ℝ) else (if i = (23 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_10 : column062 10 = fun i => if i = (2 : Fin 48) then (1 : ℝ) else (if i = (22 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_11 : column062 11 = fun i => if i = (2 : Fin 48) then (1 : ℝ) else (if i = (22 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_12 : column062 12 = fun i => if i = (17 : Fin 48) then (1 : ℝ) else (if i = (19 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_13 : column062 13 = fun i => if i = (17 : Fin 48) then (1 : ℝ) else (if i = (19 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_14 : column062 14 = fun i => if i = (16 : Fin 48) then (1 : ℝ) else (if i = (20 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_15 : column062 15 = fun i => if i = (16 : Fin 48) then (1 : ℝ) else (if i = (20 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_16 : column062 16 = fun i => if i = (4 : Fin 48) then (1 : ℝ) else (if i = (8 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_17 : column062 17 = fun i => if i = (4 : Fin 48) then (1 : ℝ) else (if i = (8 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_18 : column062 18 = fun i => if i = (10 : Fin 48) then (1 : ℝ) else (if i = (14 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_19 : column062 19 = fun i => if i = (10 : Fin 48) then (1 : ℝ) else (if i = (14 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_20 : column062 20 = fun i => if i = (5 : Fin 48) then (1 : ℝ) else (if i = (7 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_21 : column062 21 = fun i => if i = (5 : Fin 48) then (1 : ℝ) else (if i = (7 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_22 : column062 22 = fun i => if i = (11 : Fin 48) then (1 : ℝ) else (if i = (13 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_23 : column062 23 = fun i => if i = (11 : Fin 48) then (1 : ℝ) else (if i = (13 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_24 : column062 24 = fun i => if i = (24 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_25 : column062 25 = fun i => if i = (45 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_26 : column062 26 = fun i => if i = (27 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_27 : column062 27 = fun i => if i = (33 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_28 : column062 28 = fun i => if i = (30 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_29 : column062 29 = fun i => if i = (36 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_30 : column062 30 = fun i => if i = (42 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_31 : column062 31 = fun i => if i = (39 : Fin 48) then (1 : ℝ) else 0 := rfl
theorem column062_32 : column062 32 = fun i => if i = (25 : Fin 48) then (1 : ℝ) else (if i = (47 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_33 : column062 33 = fun i => if i = (25 : Fin 48) then (1 : ℝ) else (if i = (47 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_34 : column062 34 = fun i => if i = (26 : Fin 48) then (1 : ℝ) else (if i = (46 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_35 : column062 35 = fun i => if i = (26 : Fin 48) then (1 : ℝ) else (if i = (46 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_36 : column062 36 = fun i => if i = (41 : Fin 48) then (1 : ℝ) else (if i = (43 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_37 : column062 37 = fun i => if i = (41 : Fin 48) then (1 : ℝ) else (if i = (43 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_38 : column062 38 = fun i => if i = (40 : Fin 48) then (1 : ℝ) else (if i = (44 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_39 : column062 39 = fun i => if i = (40 : Fin 48) then (1 : ℝ) else (if i = (44 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_40 : column062 40 = fun i => if i = (28 : Fin 48) then (1 : ℝ) else (if i = (32 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_41 : column062 41 = fun i => if i = (28 : Fin 48) then (1 : ℝ) else (if i = (32 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_42 : column062 42 = fun i => if i = (34 : Fin 48) then (1 : ℝ) else (if i = (38 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_43 : column062 43 = fun i => if i = (34 : Fin 48) then (1 : ℝ) else (if i = (38 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_44 : column062 44 = fun i => if i = (29 : Fin 48) then (1 : ℝ) else (if i = (31 : Fin 48) then (-1 : ℝ) else 0) := rfl
theorem column062_45 : column062 45 = fun i => if i = (29 : Fin 48) then (1 : ℝ) else (if i = (31 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_46 : column062 46 = fun i => if i = (35 : Fin 48) then (1 : ℝ) else (if i = (37 : Fin 48) then (1 : ℝ) else 0) := rfl
theorem column062_47 : column062 47 = fun i => if i = (35 : Fin 48) then (1 : ℝ) else (if i = (37 : Fin 48) then (-1 : ℝ) else 0) := rfl

/-! ### literal gram / block lemmas -/
theorem gram062_0 : gram062 0 = (1 : ℝ) := rfl
theorem gram062_1 : gram062 1 = (1 : ℝ) := rfl
theorem gram062_2 : gram062 2 = (1 : ℝ) := rfl
theorem gram062_3 : gram062 3 = (1 : ℝ) := rfl
theorem gram062_4 : gram062 4 = (1 : ℝ) := rfl
theorem gram062_5 : gram062 5 = (1 : ℝ) := rfl
theorem gram062_6 : gram062 6 = (1 : ℝ) := rfl
theorem gram062_7 : gram062 7 = (1 : ℝ) := rfl
theorem gram062_8 : gram062 8 = (2 : ℝ) := rfl
theorem gram062_9 : gram062 9 = (2 : ℝ) := rfl
theorem gram062_10 : gram062 10 = (2 : ℝ) := rfl
theorem gram062_11 : gram062 11 = (2 : ℝ) := rfl
theorem gram062_12 : gram062 12 = (2 : ℝ) := rfl
theorem gram062_13 : gram062 13 = (2 : ℝ) := rfl
theorem gram062_14 : gram062 14 = (2 : ℝ) := rfl
theorem gram062_15 : gram062 15 = (2 : ℝ) := rfl
theorem gram062_16 : gram062 16 = (2 : ℝ) := rfl
theorem gram062_17 : gram062 17 = (2 : ℝ) := rfl
theorem gram062_18 : gram062 18 = (2 : ℝ) := rfl
theorem gram062_19 : gram062 19 = (2 : ℝ) := rfl
theorem gram062_20 : gram062 20 = (2 : ℝ) := rfl
theorem gram062_21 : gram062 21 = (2 : ℝ) := rfl
theorem gram062_22 : gram062 22 = (2 : ℝ) := rfl
theorem gram062_23 : gram062 23 = (2 : ℝ) := rfl
theorem gram062_24 : gram062 24 = (1 : ℝ) := rfl
theorem gram062_25 : gram062 25 = (1 : ℝ) := rfl
theorem gram062_26 : gram062 26 = (1 : ℝ) := rfl
theorem gram062_27 : gram062 27 = (1 : ℝ) := rfl
theorem gram062_28 : gram062 28 = (1 : ℝ) := rfl
theorem gram062_29 : gram062 29 = (1 : ℝ) := rfl
theorem gram062_30 : gram062 30 = (1 : ℝ) := rfl
theorem gram062_31 : gram062 31 = (1 : ℝ) := rfl
theorem gram062_32 : gram062 32 = (2 : ℝ) := rfl
theorem gram062_33 : gram062 33 = (2 : ℝ) := rfl
theorem gram062_34 : gram062 34 = (2 : ℝ) := rfl
theorem gram062_35 : gram062 35 = (2 : ℝ) := rfl
theorem gram062_36 : gram062 36 = (2 : ℝ) := rfl
theorem gram062_37 : gram062 37 = (2 : ℝ) := rfl
theorem gram062_38 : gram062 38 = (2 : ℝ) := rfl
theorem gram062_39 : gram062 39 = (2 : ℝ) := rfl
theorem gram062_40 : gram062 40 = (2 : ℝ) := rfl
theorem gram062_41 : gram062 41 = (2 : ℝ) := rfl
theorem gram062_42 : gram062 42 = (2 : ℝ) := rfl
theorem gram062_43 : gram062 43 = (2 : ℝ) := rfl
theorem gram062_44 : gram062 44 = (2 : ℝ) := rfl
theorem gram062_45 : gram062 45 = (2 : ℝ) := rfl
theorem gram062_46 : gram062 46 = (2 : ℝ) := rfl
theorem gram062_47 : gram062 47 = (2 : ℝ) := rfl
theorem blockOf062_0 : blockOf062 0 = 6 := rfl
theorem blockOf062_1 : blockOf062 1 = 7 := rfl
theorem blockOf062_2 : blockOf062 2 = 0 := rfl
theorem blockOf062_3 : blockOf062 3 = 0 := rfl
theorem blockOf062_4 : blockOf062 4 = 1 := rfl
theorem blockOf062_5 : blockOf062 5 = 1 := rfl
theorem blockOf062_6 : blockOf062 6 = 2 := rfl
theorem blockOf062_7 : blockOf062 7 = 3 := rfl
theorem blockOf062_8 : blockOf062 8 = 8 := rfl
theorem blockOf062_9 : blockOf062 9 = 9 := rfl
theorem blockOf062_10 : blockOf062 10 = 10 := rfl
theorem blockOf062_11 : blockOf062 11 = 11 := rfl
theorem blockOf062_12 : blockOf062 12 = 0 := rfl
theorem blockOf062_13 : blockOf062 13 = 12 := rfl
theorem blockOf062_14 : blockOf062 14 = 1 := rfl
theorem blockOf062_15 : blockOf062 15 = 13 := rfl
theorem blockOf062_16 : blockOf062 16 = 2 := rfl
theorem blockOf062_17 : blockOf062 17 = 4 := rfl
theorem blockOf062_18 : blockOf062 18 = 2 := rfl
theorem blockOf062_19 : blockOf062 19 = 4 := rfl
theorem blockOf062_20 : blockOf062 20 = 3 := rfl
theorem blockOf062_21 : blockOf062 21 = 5 := rfl
theorem blockOf062_22 : blockOf062 22 = 3 := rfl
theorem blockOf062_23 : blockOf062 23 = 5 := rfl
theorem blockOf062_24 : blockOf062 24 = 7 := rfl
theorem blockOf062_25 : blockOf062 25 = 6 := rfl
theorem blockOf062_26 : blockOf062 26 = 1 := rfl
theorem blockOf062_27 : blockOf062 27 = 1 := rfl
theorem blockOf062_28 : blockOf062 28 = 0 := rfl
theorem blockOf062_29 : blockOf062 29 = 0 := rfl
theorem blockOf062_30 : blockOf062 30 = 3 := rfl
theorem blockOf062_31 : blockOf062 31 = 2 := rfl
theorem blockOf062_32 : blockOf062 32 = 11 := rfl
theorem blockOf062_33 : blockOf062 33 = 10 := rfl
theorem blockOf062_34 : blockOf062 34 = 9 := rfl
theorem blockOf062_35 : blockOf062 35 = 8 := rfl
theorem blockOf062_36 : blockOf062 36 = 1 := rfl
theorem blockOf062_37 : blockOf062 37 = 13 := rfl
theorem blockOf062_38 : blockOf062 38 = 0 := rfl
theorem blockOf062_39 : blockOf062 39 = 12 := rfl
theorem blockOf062_40 : blockOf062 40 = 3 := rfl
theorem blockOf062_41 : blockOf062 41 = 5 := rfl
theorem blockOf062_42 : blockOf062 42 = 3 := rfl
theorem blockOf062_43 : blockOf062 43 = 5 := rfl
theorem blockOf062_44 : blockOf062 44 = 2 := rfl
theorem blockOf062_45 : blockOf062 45 = 4 := rfl
theorem blockOf062_46 : blockOf062 46 = 2 := rfl
theorem blockOf062_47 : blockOf062 47 = 4 := rfl
theorem blockSet062_0 : blockSet062 0 = {2, 3, 12, 28, 29, 38} := rfl
theorem blockSet062_1 : blockSet062 1 = {4, 5, 14, 26, 27, 36} := rfl
theorem blockSet062_2 : blockSet062 2 = {6, 16, 18, 31, 44, 46} := rfl
theorem blockSet062_3 : blockSet062 3 = {7, 20, 22, 30, 40, 42} := rfl
theorem blockSet062_4 : blockSet062 4 = {17, 19, 45, 47} := rfl
theorem blockSet062_5 : blockSet062 5 = {21, 23, 41, 43} := rfl
theorem blockSet062_6 : blockSet062 6 = {0, 25} := rfl
theorem blockSet062_7 : blockSet062 7 = {1, 24} := rfl
theorem blockSet062_8 : blockSet062 8 = {8, 35} := rfl
theorem blockSet062_9 : blockSet062 9 = {9, 34} := rfl
theorem blockSet062_10 : blockSet062 10 = {10, 33} := rfl
theorem blockSet062_11 : blockSet062 11 = {11, 32} := rfl
theorem blockSet062_12 : blockSet062 12 = {13, 39} := rfl
theorem blockSet062_13 : blockSet062 13 = {15, 37} := rfl

/-! ### sparse slot lemmas of the coordinate map (each original slot meets at most two columns) -/
theorem toOriginal062_slot_0 (y : Fin 48 → ℝ) : toOriginal062 y 0 = y 0 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_1 (y : Fin 48 → ℝ) : toOriginal062 y 1 = y 8 + y 9 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_2 (y : Fin 48 → ℝ) : toOriginal062 y 2 = y 10 + y 11 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_3 (y : Fin 48 → ℝ) : toOriginal062 y 3 = y 2 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_4 (y : Fin 48 → ℝ) : toOriginal062 y 4 = y 16 + y 17 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_5 (y : Fin 48 → ℝ) : toOriginal062 y 5 = y 20 + y 21 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_6 (y : Fin 48 → ℝ) : toOriginal062 y 6 = y 4 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_7 (y : Fin 48 → ℝ) : toOriginal062 y 7 = -y 20 + y 21 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_8 (y : Fin 48 → ℝ) : toOriginal062 y 8 = y 16 - y 17 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_9 (y : Fin 48 → ℝ) : toOriginal062 y 9 = y 3 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_10 (y : Fin 48 → ℝ) : toOriginal062 y 10 = y 18 + y 19 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_11 (y : Fin 48 → ℝ) : toOriginal062 y 11 = y 22 + y 23 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_12 (y : Fin 48 → ℝ) : toOriginal062 y 12 = y 5 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_13 (y : Fin 48 → ℝ) : toOriginal062 y 13 = y 22 - y 23 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_14 (y : Fin 48 → ℝ) : toOriginal062 y 14 = -y 18 + y 19 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_15 (y : Fin 48 → ℝ) : toOriginal062 y 15 = y 7 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_16 (y : Fin 48 → ℝ) : toOriginal062 y 16 = y 14 + y 15 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_17 (y : Fin 48 → ℝ) : toOriginal062 y 17 = y 12 + y 13 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_18 (y : Fin 48 → ℝ) : toOriginal062 y 18 = y 6 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_19 (y : Fin 48 → ℝ) : toOriginal062 y 19 = -y 12 + y 13 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_20 (y : Fin 48 → ℝ) : toOriginal062 y 20 = y 14 - y 15 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_21 (y : Fin 48 → ℝ) : toOriginal062 y 21 = y 1 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_22 (y : Fin 48 → ℝ) : toOriginal062 y 22 = y 10 - y 11 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_23 (y : Fin 48 → ℝ) : toOriginal062 y 23 = y 8 - y 9 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_24 (y : Fin 48 → ℝ) : toOriginal062 y 24 = y 24 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_25 (y : Fin 48 → ℝ) : toOriginal062 y 25 = y 32 + y 33 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_26 (y : Fin 48 → ℝ) : toOriginal062 y 26 = y 34 + y 35 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_27 (y : Fin 48 → ℝ) : toOriginal062 y 27 = y 26 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_28 (y : Fin 48 → ℝ) : toOriginal062 y 28 = y 40 + y 41 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_29 (y : Fin 48 → ℝ) : toOriginal062 y 29 = y 44 + y 45 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_30 (y : Fin 48 → ℝ) : toOriginal062 y 30 = y 28 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_31 (y : Fin 48 → ℝ) : toOriginal062 y 31 = -y 44 + y 45 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_32 (y : Fin 48 → ℝ) : toOriginal062 y 32 = y 40 - y 41 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_33 (y : Fin 48 → ℝ) : toOriginal062 y 33 = y 27 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_34 (y : Fin 48 → ℝ) : toOriginal062 y 34 = y 42 + y 43 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_35 (y : Fin 48 → ℝ) : toOriginal062 y 35 = y 46 + y 47 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_36 (y : Fin 48 → ℝ) : toOriginal062 y 36 = y 29 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_37 (y : Fin 48 → ℝ) : toOriginal062 y 37 = y 46 - y 47 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_38 (y : Fin 48 → ℝ) : toOriginal062 y 38 = -y 42 + y 43 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_39 (y : Fin 48 → ℝ) : toOriginal062 y 39 = y 31 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_40 (y : Fin 48 → ℝ) : toOriginal062 y 40 = y 38 + y 39 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_41 (y : Fin 48 → ℝ) : toOriginal062 y 41 = y 36 + y 37 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_42 (y : Fin 48 → ℝ) : toOriginal062 y 42 = y 30 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_43 (y : Fin 48 → ℝ) : toOriginal062 y 43 = -y 36 + y 37 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_44 (y : Fin 48 → ℝ) : toOriginal062 y 44 = y 38 - y 39 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_45 (y : Fin 48 → ℝ) : toOriginal062 y 45 = y 25 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_46 (y : Fin 48 → ℝ) : toOriginal062 y 46 = y 34 - y 35 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring
theorem toOriginal062_slot_47 (y : Fin 48 → ℝ) : toOriginal062 y 47 = y 32 - y 33 := by
  simp only [toOriginal062, sum_univ_48_057, column062_0, column062_1, column062_2, column062_3, column062_4, column062_5, column062_6, column062_7, column062_8, column062_9, column062_10, column062_11, column062_12, column062_13, column062_14, column062_15, column062_16, column062_17, column062_18, column062_19, column062_20, column062_21, column062_22, column062_23, column062_24, column062_25, column062_26, column062_27, column062_28, column062_29, column062_30, column062_31, column062_32, column062_33, column062_34, column062_35, column062_36, column062_37, column062_38, column062_39, column062_40, column062_41, column062_42, column062_43, column062_44, column062_45, column062_46, column062_47]
  simp <;> ring

/-! ### literal projector data of accepted054 at every slot (kernel-checked) -/
theorem paired054_0 : paired054 0 = true := by decide
theorem partner054_0 : partner054 0 = 45 := by decide
theorem sgnPos054_0 : sgnPos054 0 = false := by decide
theorem sgn054_0 : sgn054 0 = (-1 : ℝ) := by simp [sgn054, sgnPos054_0]
theorem paired054_1 : paired054 1 = true := by decide
theorem partner054_1 : partner054 1 = 46 := by decide
theorem sgnPos054_1 : sgnPos054 1 = false := by decide
theorem sgn054_1 : sgn054 1 = (-1 : ℝ) := by simp [sgn054, sgnPos054_1]
theorem paired054_2 : paired054 2 = true := by decide
theorem partner054_2 : partner054 2 = 47 := by decide
theorem sgnPos054_2 : sgnPos054 2 = false := by decide
theorem sgn054_2 : sgn054 2 = (-1 : ℝ) := by simp [sgn054, sgnPos054_2]
theorem paired054_3 : paired054 3 = false := by decide
theorem paired054_4 : paired054 4 = false := by decide
theorem paired054_5 : paired054 5 = false := by decide
theorem paired054_6 : paired054 6 = false := by decide
theorem paired054_7 : paired054 7 = false := by decide
theorem paired054_8 : paired054 8 = false := by decide
theorem paired054_9 : paired054 9 = true := by decide
theorem partner054_9 : partner054 9 = 36 := by decide
theorem sgnPos054_9 : sgnPos054 9 = true := by decide
theorem sgn054_9 : sgn054 9 = (1 : ℝ) := by simp [sgn054, sgnPos054_9]
theorem paired054_10 : paired054 10 = true := by decide
theorem partner054_10 : partner054 10 = 37 := by decide
theorem sgnPos054_10 : sgnPos054 10 = true := by decide
theorem sgn054_10 : sgn054 10 = (1 : ℝ) := by simp [sgn054, sgnPos054_10]
theorem paired054_11 : paired054 11 = true := by decide
theorem partner054_11 : partner054 11 = 38 := by decide
theorem sgnPos054_11 : sgnPos054 11 = true := by decide
theorem sgn054_11 : sgn054 11 = (1 : ℝ) := by simp [sgn054, sgnPos054_11]
theorem paired054_12 : paired054 12 = true := by decide
theorem partner054_12 : partner054 12 = 33 := by decide
theorem sgnPos054_12 : sgnPos054 12 = false := by decide
theorem sgn054_12 : sgn054 12 = (-1 : ℝ) := by simp [sgn054, sgnPos054_12]
theorem paired054_13 : paired054 13 = true := by decide
theorem partner054_13 : partner054 13 = 34 := by decide
theorem sgnPos054_13 : sgnPos054 13 = false := by decide
theorem sgn054_13 : sgn054 13 = (-1 : ℝ) := by simp [sgn054, sgnPos054_13]
theorem paired054_14 : paired054 14 = true := by decide
theorem partner054_14 : partner054 14 = 35 := by decide
theorem sgnPos054_14 : sgnPos054 14 = false := by decide
theorem sgn054_14 : sgn054 14 = (-1 : ℝ) := by simp [sgn054, sgnPos054_14]
theorem paired054_15 : paired054 15 = false := by decide
theorem paired054_16 : paired054 16 = false := by decide
theorem paired054_17 : paired054 17 = false := by decide
theorem paired054_18 : paired054 18 = false := by decide
theorem paired054_19 : paired054 19 = false := by decide
theorem paired054_20 : paired054 20 = false := by decide
theorem paired054_21 : paired054 21 = true := by decide
theorem partner054_21 : partner054 21 = 24 := by decide
theorem sgnPos054_21 : sgnPos054 21 = true := by decide
theorem sgn054_21 : sgn054 21 = (1 : ℝ) := by simp [sgn054, sgnPos054_21]
theorem paired054_22 : paired054 22 = true := by decide
theorem partner054_22 : partner054 22 = 25 := by decide
theorem sgnPos054_22 : sgnPos054 22 = true := by decide
theorem sgn054_22 : sgn054 22 = (1 : ℝ) := by simp [sgn054, sgnPos054_22]
theorem paired054_23 : paired054 23 = true := by decide
theorem partner054_23 : partner054 23 = 26 := by decide
theorem sgnPos054_23 : sgnPos054 23 = true := by decide
theorem sgn054_23 : sgn054 23 = (1 : ℝ) := by simp [sgn054, sgnPos054_23]
theorem paired054_24 : paired054 24 = true := by decide
theorem partner054_24 : partner054 24 = 21 := by decide
theorem sgnPos054_24 : sgnPos054 24 = true := by decide
theorem sgn054_24 : sgn054 24 = (1 : ℝ) := by simp [sgn054, sgnPos054_24]
theorem paired054_25 : paired054 25 = true := by decide
theorem partner054_25 : partner054 25 = 22 := by decide
theorem sgnPos054_25 : sgnPos054 25 = true := by decide
theorem sgn054_25 : sgn054 25 = (1 : ℝ) := by simp [sgn054, sgnPos054_25]
theorem paired054_26 : paired054 26 = true := by decide
theorem partner054_26 : partner054 26 = 23 := by decide
theorem sgnPos054_26 : sgnPos054 26 = true := by decide
theorem sgn054_26 : sgn054 26 = (1 : ℝ) := by simp [sgn054, sgnPos054_26]
theorem paired054_27 : paired054 27 = false := by decide
theorem paired054_28 : paired054 28 = false := by decide
theorem paired054_29 : paired054 29 = false := by decide
theorem paired054_30 : paired054 30 = false := by decide
theorem paired054_31 : paired054 31 = false := by decide
theorem paired054_32 : paired054 32 = false := by decide
theorem paired054_33 : paired054 33 = true := by decide
theorem partner054_33 : partner054 33 = 12 := by decide
theorem sgnPos054_33 : sgnPos054 33 = false := by decide
theorem sgn054_33 : sgn054 33 = (-1 : ℝ) := by simp [sgn054, sgnPos054_33]
theorem paired054_34 : paired054 34 = true := by decide
theorem partner054_34 : partner054 34 = 13 := by decide
theorem sgnPos054_34 : sgnPos054 34 = false := by decide
theorem sgn054_34 : sgn054 34 = (-1 : ℝ) := by simp [sgn054, sgnPos054_34]
theorem paired054_35 : paired054 35 = true := by decide
theorem partner054_35 : partner054 35 = 14 := by decide
theorem sgnPos054_35 : sgnPos054 35 = false := by decide
theorem sgn054_35 : sgn054 35 = (-1 : ℝ) := by simp [sgn054, sgnPos054_35]
theorem paired054_36 : paired054 36 = true := by decide
theorem partner054_36 : partner054 36 = 9 := by decide
theorem sgnPos054_36 : sgnPos054 36 = true := by decide
theorem sgn054_36 : sgn054 36 = (1 : ℝ) := by simp [sgn054, sgnPos054_36]
theorem paired054_37 : paired054 37 = true := by decide
theorem partner054_37 : partner054 37 = 10 := by decide
theorem sgnPos054_37 : sgnPos054 37 = true := by decide
theorem sgn054_37 : sgn054 37 = (1 : ℝ) := by simp [sgn054, sgnPos054_37]
theorem paired054_38 : paired054 38 = true := by decide
theorem partner054_38 : partner054 38 = 11 := by decide
theorem sgnPos054_38 : sgnPos054 38 = true := by decide
theorem sgn054_38 : sgn054 38 = (1 : ℝ) := by simp [sgn054, sgnPos054_38]
theorem paired054_39 : paired054 39 = false := by decide
theorem paired054_40 : paired054 40 = false := by decide
theorem paired054_41 : paired054 41 = false := by decide
theorem paired054_42 : paired054 42 = false := by decide
theorem paired054_43 : paired054 43 = false := by decide
theorem paired054_44 : paired054 44 = false := by decide
theorem paired054_45 : paired054 45 = true := by decide
theorem partner054_45 : partner054 45 = 0 := by decide
theorem sgnPos054_45 : sgnPos054 45 = false := by decide
theorem sgn054_45 : sgn054 45 = (-1 : ℝ) := by simp [sgn054, sgnPos054_45]
theorem paired054_46 : paired054 46 = true := by decide
theorem partner054_46 : partner054 46 = 1 := by decide
theorem sgnPos054_46 : sgnPos054 46 = false := by decide
theorem sgn054_46 : sgn054 46 = (-1 : ℝ) := by simp [sgn054, sgnPos054_46]
theorem paired054_47 : paired054 47 = true := by decide
theorem partner054_47 : partner054 47 = 2 := by decide
theorem sgnPos054_47 : sgnPos054 47 = false := by decide
theorem sgn054_47 : sgn054 47 = (-1 : ℝ) := by simp [sgn054, sgnPos054_47]

/-! ### projector slot lemmas -/
theorem proj0_slot_0 (x : Fin 48 → ℝ) : project054 0 x 0 = (x 0 + (-1 : ℝ) * x 45) / 2 := by
  rw [project054_zero, if_pos paired054_0, partner054_0, sgn054_0]
theorem proj1_slot_0 (x : Fin 48 → ℝ) : project054 1 x 0 = 0 := by
  rw [project054_one, if_pos paired054_0]
theorem proj2_slot_0 (x : Fin 48 → ℝ) : project054 2 x 0 = (x 0 - (-1 : ℝ) * x 45) / 2 := by
  rw [project054_two, if_pos paired054_0, partner054_0, sgn054_0]
theorem proj0_slot_1 (x : Fin 48 → ℝ) : project054 0 x 1 = (x 1 + (-1 : ℝ) * x 46) / 2 := by
  rw [project054_zero, if_pos paired054_1, partner054_1, sgn054_1]
theorem proj1_slot_1 (x : Fin 48 → ℝ) : project054 1 x 1 = 0 := by
  rw [project054_one, if_pos paired054_1]
theorem proj2_slot_1 (x : Fin 48 → ℝ) : project054 2 x 1 = (x 1 - (-1 : ℝ) * x 46) / 2 := by
  rw [project054_two, if_pos paired054_1, partner054_1, sgn054_1]
theorem proj0_slot_2 (x : Fin 48 → ℝ) : project054 0 x 2 = (x 2 + (-1 : ℝ) * x 47) / 2 := by
  rw [project054_zero, if_pos paired054_2, partner054_2, sgn054_2]
theorem proj1_slot_2 (x : Fin 48 → ℝ) : project054 1 x 2 = 0 := by
  rw [project054_one, if_pos paired054_2]
theorem proj2_slot_2 (x : Fin 48 → ℝ) : project054 2 x 2 = (x 2 - (-1 : ℝ) * x 47) / 2 := by
  rw [project054_two, if_pos paired054_2, partner054_2, sgn054_2]
theorem proj0_slot_3 (x : Fin 48 → ℝ) : project054 0 x 3 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_3])]
theorem proj1_slot_3 (x : Fin 48 → ℝ) : project054 1 x 3 = x 3 := by
  rw [project054_one, if_neg (by simp [paired054_3])]
theorem proj2_slot_3 (x : Fin 48 → ℝ) : project054 2 x 3 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_3])]
theorem proj0_slot_4 (x : Fin 48 → ℝ) : project054 0 x 4 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_4])]
theorem proj1_slot_4 (x : Fin 48 → ℝ) : project054 1 x 4 = x 4 := by
  rw [project054_one, if_neg (by simp [paired054_4])]
theorem proj2_slot_4 (x : Fin 48 → ℝ) : project054 2 x 4 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_4])]
theorem proj0_slot_5 (x : Fin 48 → ℝ) : project054 0 x 5 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_5])]
theorem proj1_slot_5 (x : Fin 48 → ℝ) : project054 1 x 5 = x 5 := by
  rw [project054_one, if_neg (by simp [paired054_5])]
theorem proj2_slot_5 (x : Fin 48 → ℝ) : project054 2 x 5 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_5])]
theorem proj0_slot_6 (x : Fin 48 → ℝ) : project054 0 x 6 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_6])]
theorem proj1_slot_6 (x : Fin 48 → ℝ) : project054 1 x 6 = x 6 := by
  rw [project054_one, if_neg (by simp [paired054_6])]
theorem proj2_slot_6 (x : Fin 48 → ℝ) : project054 2 x 6 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_6])]
theorem proj0_slot_7 (x : Fin 48 → ℝ) : project054 0 x 7 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_7])]
theorem proj1_slot_7 (x : Fin 48 → ℝ) : project054 1 x 7 = x 7 := by
  rw [project054_one, if_neg (by simp [paired054_7])]
theorem proj2_slot_7 (x : Fin 48 → ℝ) : project054 2 x 7 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_7])]
theorem proj0_slot_8 (x : Fin 48 → ℝ) : project054 0 x 8 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_8])]
theorem proj1_slot_8 (x : Fin 48 → ℝ) : project054 1 x 8 = x 8 := by
  rw [project054_one, if_neg (by simp [paired054_8])]
theorem proj2_slot_8 (x : Fin 48 → ℝ) : project054 2 x 8 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_8])]
theorem proj0_slot_9 (x : Fin 48 → ℝ) : project054 0 x 9 = (x 9 + (1 : ℝ) * x 36) / 2 := by
  rw [project054_zero, if_pos paired054_9, partner054_9, sgn054_9]
theorem proj1_slot_9 (x : Fin 48 → ℝ) : project054 1 x 9 = 0 := by
  rw [project054_one, if_pos paired054_9]
theorem proj2_slot_9 (x : Fin 48 → ℝ) : project054 2 x 9 = (x 9 - (1 : ℝ) * x 36) / 2 := by
  rw [project054_two, if_pos paired054_9, partner054_9, sgn054_9]
theorem proj0_slot_10 (x : Fin 48 → ℝ) : project054 0 x 10 = (x 10 + (1 : ℝ) * x 37) / 2 := by
  rw [project054_zero, if_pos paired054_10, partner054_10, sgn054_10]
theorem proj1_slot_10 (x : Fin 48 → ℝ) : project054 1 x 10 = 0 := by
  rw [project054_one, if_pos paired054_10]
theorem proj2_slot_10 (x : Fin 48 → ℝ) : project054 2 x 10 = (x 10 - (1 : ℝ) * x 37) / 2 := by
  rw [project054_two, if_pos paired054_10, partner054_10, sgn054_10]
theorem proj0_slot_11 (x : Fin 48 → ℝ) : project054 0 x 11 = (x 11 + (1 : ℝ) * x 38) / 2 := by
  rw [project054_zero, if_pos paired054_11, partner054_11, sgn054_11]
theorem proj1_slot_11 (x : Fin 48 → ℝ) : project054 1 x 11 = 0 := by
  rw [project054_one, if_pos paired054_11]
theorem proj2_slot_11 (x : Fin 48 → ℝ) : project054 2 x 11 = (x 11 - (1 : ℝ) * x 38) / 2 := by
  rw [project054_two, if_pos paired054_11, partner054_11, sgn054_11]
theorem proj0_slot_12 (x : Fin 48 → ℝ) : project054 0 x 12 = (x 12 + (-1 : ℝ) * x 33) / 2 := by
  rw [project054_zero, if_pos paired054_12, partner054_12, sgn054_12]
theorem proj1_slot_12 (x : Fin 48 → ℝ) : project054 1 x 12 = 0 := by
  rw [project054_one, if_pos paired054_12]
theorem proj2_slot_12 (x : Fin 48 → ℝ) : project054 2 x 12 = (x 12 - (-1 : ℝ) * x 33) / 2 := by
  rw [project054_two, if_pos paired054_12, partner054_12, sgn054_12]
theorem proj0_slot_13 (x : Fin 48 → ℝ) : project054 0 x 13 = (x 13 + (-1 : ℝ) * x 34) / 2 := by
  rw [project054_zero, if_pos paired054_13, partner054_13, sgn054_13]
theorem proj1_slot_13 (x : Fin 48 → ℝ) : project054 1 x 13 = 0 := by
  rw [project054_one, if_pos paired054_13]
theorem proj2_slot_13 (x : Fin 48 → ℝ) : project054 2 x 13 = (x 13 - (-1 : ℝ) * x 34) / 2 := by
  rw [project054_two, if_pos paired054_13, partner054_13, sgn054_13]
theorem proj0_slot_14 (x : Fin 48 → ℝ) : project054 0 x 14 = (x 14 + (-1 : ℝ) * x 35) / 2 := by
  rw [project054_zero, if_pos paired054_14, partner054_14, sgn054_14]
theorem proj1_slot_14 (x : Fin 48 → ℝ) : project054 1 x 14 = 0 := by
  rw [project054_one, if_pos paired054_14]
theorem proj2_slot_14 (x : Fin 48 → ℝ) : project054 2 x 14 = (x 14 - (-1 : ℝ) * x 35) / 2 := by
  rw [project054_two, if_pos paired054_14, partner054_14, sgn054_14]
theorem proj0_slot_15 (x : Fin 48 → ℝ) : project054 0 x 15 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_15])]
theorem proj1_slot_15 (x : Fin 48 → ℝ) : project054 1 x 15 = x 15 := by
  rw [project054_one, if_neg (by simp [paired054_15])]
theorem proj2_slot_15 (x : Fin 48 → ℝ) : project054 2 x 15 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_15])]
theorem proj0_slot_16 (x : Fin 48 → ℝ) : project054 0 x 16 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_16])]
theorem proj1_slot_16 (x : Fin 48 → ℝ) : project054 1 x 16 = x 16 := by
  rw [project054_one, if_neg (by simp [paired054_16])]
theorem proj2_slot_16 (x : Fin 48 → ℝ) : project054 2 x 16 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_16])]
theorem proj0_slot_17 (x : Fin 48 → ℝ) : project054 0 x 17 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_17])]
theorem proj1_slot_17 (x : Fin 48 → ℝ) : project054 1 x 17 = x 17 := by
  rw [project054_one, if_neg (by simp [paired054_17])]
theorem proj2_slot_17 (x : Fin 48 → ℝ) : project054 2 x 17 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_17])]
theorem proj0_slot_18 (x : Fin 48 → ℝ) : project054 0 x 18 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_18])]
theorem proj1_slot_18 (x : Fin 48 → ℝ) : project054 1 x 18 = x 18 := by
  rw [project054_one, if_neg (by simp [paired054_18])]
theorem proj2_slot_18 (x : Fin 48 → ℝ) : project054 2 x 18 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_18])]
theorem proj0_slot_19 (x : Fin 48 → ℝ) : project054 0 x 19 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_19])]
theorem proj1_slot_19 (x : Fin 48 → ℝ) : project054 1 x 19 = x 19 := by
  rw [project054_one, if_neg (by simp [paired054_19])]
theorem proj2_slot_19 (x : Fin 48 → ℝ) : project054 2 x 19 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_19])]
theorem proj0_slot_20 (x : Fin 48 → ℝ) : project054 0 x 20 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_20])]
theorem proj1_slot_20 (x : Fin 48 → ℝ) : project054 1 x 20 = x 20 := by
  rw [project054_one, if_neg (by simp [paired054_20])]
theorem proj2_slot_20 (x : Fin 48 → ℝ) : project054 2 x 20 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_20])]
theorem proj0_slot_21 (x : Fin 48 → ℝ) : project054 0 x 21 = (x 21 + (1 : ℝ) * x 24) / 2 := by
  rw [project054_zero, if_pos paired054_21, partner054_21, sgn054_21]
theorem proj1_slot_21 (x : Fin 48 → ℝ) : project054 1 x 21 = 0 := by
  rw [project054_one, if_pos paired054_21]
theorem proj2_slot_21 (x : Fin 48 → ℝ) : project054 2 x 21 = (x 21 - (1 : ℝ) * x 24) / 2 := by
  rw [project054_two, if_pos paired054_21, partner054_21, sgn054_21]
theorem proj0_slot_22 (x : Fin 48 → ℝ) : project054 0 x 22 = (x 22 + (1 : ℝ) * x 25) / 2 := by
  rw [project054_zero, if_pos paired054_22, partner054_22, sgn054_22]
theorem proj1_slot_22 (x : Fin 48 → ℝ) : project054 1 x 22 = 0 := by
  rw [project054_one, if_pos paired054_22]
theorem proj2_slot_22 (x : Fin 48 → ℝ) : project054 2 x 22 = (x 22 - (1 : ℝ) * x 25) / 2 := by
  rw [project054_two, if_pos paired054_22, partner054_22, sgn054_22]
theorem proj0_slot_23 (x : Fin 48 → ℝ) : project054 0 x 23 = (x 23 + (1 : ℝ) * x 26) / 2 := by
  rw [project054_zero, if_pos paired054_23, partner054_23, sgn054_23]
theorem proj1_slot_23 (x : Fin 48 → ℝ) : project054 1 x 23 = 0 := by
  rw [project054_one, if_pos paired054_23]
theorem proj2_slot_23 (x : Fin 48 → ℝ) : project054 2 x 23 = (x 23 - (1 : ℝ) * x 26) / 2 := by
  rw [project054_two, if_pos paired054_23, partner054_23, sgn054_23]
theorem proj0_slot_24 (x : Fin 48 → ℝ) : project054 0 x 24 = (x 24 + (1 : ℝ) * x 21) / 2 := by
  rw [project054_zero, if_pos paired054_24, partner054_24, sgn054_24]
theorem proj1_slot_24 (x : Fin 48 → ℝ) : project054 1 x 24 = 0 := by
  rw [project054_one, if_pos paired054_24]
theorem proj2_slot_24 (x : Fin 48 → ℝ) : project054 2 x 24 = (x 24 - (1 : ℝ) * x 21) / 2 := by
  rw [project054_two, if_pos paired054_24, partner054_24, sgn054_24]
theorem proj0_slot_25 (x : Fin 48 → ℝ) : project054 0 x 25 = (x 25 + (1 : ℝ) * x 22) / 2 := by
  rw [project054_zero, if_pos paired054_25, partner054_25, sgn054_25]
theorem proj1_slot_25 (x : Fin 48 → ℝ) : project054 1 x 25 = 0 := by
  rw [project054_one, if_pos paired054_25]
theorem proj2_slot_25 (x : Fin 48 → ℝ) : project054 2 x 25 = (x 25 - (1 : ℝ) * x 22) / 2 := by
  rw [project054_two, if_pos paired054_25, partner054_25, sgn054_25]
theorem proj0_slot_26 (x : Fin 48 → ℝ) : project054 0 x 26 = (x 26 + (1 : ℝ) * x 23) / 2 := by
  rw [project054_zero, if_pos paired054_26, partner054_26, sgn054_26]
theorem proj1_slot_26 (x : Fin 48 → ℝ) : project054 1 x 26 = 0 := by
  rw [project054_one, if_pos paired054_26]
theorem proj2_slot_26 (x : Fin 48 → ℝ) : project054 2 x 26 = (x 26 - (1 : ℝ) * x 23) / 2 := by
  rw [project054_two, if_pos paired054_26, partner054_26, sgn054_26]
theorem proj0_slot_27 (x : Fin 48 → ℝ) : project054 0 x 27 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_27])]
theorem proj1_slot_27 (x : Fin 48 → ℝ) : project054 1 x 27 = x 27 := by
  rw [project054_one, if_neg (by simp [paired054_27])]
theorem proj2_slot_27 (x : Fin 48 → ℝ) : project054 2 x 27 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_27])]
theorem proj0_slot_28 (x : Fin 48 → ℝ) : project054 0 x 28 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_28])]
theorem proj1_slot_28 (x : Fin 48 → ℝ) : project054 1 x 28 = x 28 := by
  rw [project054_one, if_neg (by simp [paired054_28])]
theorem proj2_slot_28 (x : Fin 48 → ℝ) : project054 2 x 28 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_28])]
theorem proj0_slot_29 (x : Fin 48 → ℝ) : project054 0 x 29 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_29])]
theorem proj1_slot_29 (x : Fin 48 → ℝ) : project054 1 x 29 = x 29 := by
  rw [project054_one, if_neg (by simp [paired054_29])]
theorem proj2_slot_29 (x : Fin 48 → ℝ) : project054 2 x 29 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_29])]
theorem proj0_slot_30 (x : Fin 48 → ℝ) : project054 0 x 30 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_30])]
theorem proj1_slot_30 (x : Fin 48 → ℝ) : project054 1 x 30 = x 30 := by
  rw [project054_one, if_neg (by simp [paired054_30])]
theorem proj2_slot_30 (x : Fin 48 → ℝ) : project054 2 x 30 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_30])]
theorem proj0_slot_31 (x : Fin 48 → ℝ) : project054 0 x 31 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_31])]
theorem proj1_slot_31 (x : Fin 48 → ℝ) : project054 1 x 31 = x 31 := by
  rw [project054_one, if_neg (by simp [paired054_31])]
theorem proj2_slot_31 (x : Fin 48 → ℝ) : project054 2 x 31 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_31])]
theorem proj0_slot_32 (x : Fin 48 → ℝ) : project054 0 x 32 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_32])]
theorem proj1_slot_32 (x : Fin 48 → ℝ) : project054 1 x 32 = x 32 := by
  rw [project054_one, if_neg (by simp [paired054_32])]
theorem proj2_slot_32 (x : Fin 48 → ℝ) : project054 2 x 32 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_32])]
theorem proj0_slot_33 (x : Fin 48 → ℝ) : project054 0 x 33 = (x 33 + (-1 : ℝ) * x 12) / 2 := by
  rw [project054_zero, if_pos paired054_33, partner054_33, sgn054_33]
theorem proj1_slot_33 (x : Fin 48 → ℝ) : project054 1 x 33 = 0 := by
  rw [project054_one, if_pos paired054_33]
theorem proj2_slot_33 (x : Fin 48 → ℝ) : project054 2 x 33 = (x 33 - (-1 : ℝ) * x 12) / 2 := by
  rw [project054_two, if_pos paired054_33, partner054_33, sgn054_33]
theorem proj0_slot_34 (x : Fin 48 → ℝ) : project054 0 x 34 = (x 34 + (-1 : ℝ) * x 13) / 2 := by
  rw [project054_zero, if_pos paired054_34, partner054_34, sgn054_34]
theorem proj1_slot_34 (x : Fin 48 → ℝ) : project054 1 x 34 = 0 := by
  rw [project054_one, if_pos paired054_34]
theorem proj2_slot_34 (x : Fin 48 → ℝ) : project054 2 x 34 = (x 34 - (-1 : ℝ) * x 13) / 2 := by
  rw [project054_two, if_pos paired054_34, partner054_34, sgn054_34]
theorem proj0_slot_35 (x : Fin 48 → ℝ) : project054 0 x 35 = (x 35 + (-1 : ℝ) * x 14) / 2 := by
  rw [project054_zero, if_pos paired054_35, partner054_35, sgn054_35]
theorem proj1_slot_35 (x : Fin 48 → ℝ) : project054 1 x 35 = 0 := by
  rw [project054_one, if_pos paired054_35]
theorem proj2_slot_35 (x : Fin 48 → ℝ) : project054 2 x 35 = (x 35 - (-1 : ℝ) * x 14) / 2 := by
  rw [project054_two, if_pos paired054_35, partner054_35, sgn054_35]
theorem proj0_slot_36 (x : Fin 48 → ℝ) : project054 0 x 36 = (x 36 + (1 : ℝ) * x 9) / 2 := by
  rw [project054_zero, if_pos paired054_36, partner054_36, sgn054_36]
theorem proj1_slot_36 (x : Fin 48 → ℝ) : project054 1 x 36 = 0 := by
  rw [project054_one, if_pos paired054_36]
theorem proj2_slot_36 (x : Fin 48 → ℝ) : project054 2 x 36 = (x 36 - (1 : ℝ) * x 9) / 2 := by
  rw [project054_two, if_pos paired054_36, partner054_36, sgn054_36]
theorem proj0_slot_37 (x : Fin 48 → ℝ) : project054 0 x 37 = (x 37 + (1 : ℝ) * x 10) / 2 := by
  rw [project054_zero, if_pos paired054_37, partner054_37, sgn054_37]
theorem proj1_slot_37 (x : Fin 48 → ℝ) : project054 1 x 37 = 0 := by
  rw [project054_one, if_pos paired054_37]
theorem proj2_slot_37 (x : Fin 48 → ℝ) : project054 2 x 37 = (x 37 - (1 : ℝ) * x 10) / 2 := by
  rw [project054_two, if_pos paired054_37, partner054_37, sgn054_37]
theorem proj0_slot_38 (x : Fin 48 → ℝ) : project054 0 x 38 = (x 38 + (1 : ℝ) * x 11) / 2 := by
  rw [project054_zero, if_pos paired054_38, partner054_38, sgn054_38]
theorem proj1_slot_38 (x : Fin 48 → ℝ) : project054 1 x 38 = 0 := by
  rw [project054_one, if_pos paired054_38]
theorem proj2_slot_38 (x : Fin 48 → ℝ) : project054 2 x 38 = (x 38 - (1 : ℝ) * x 11) / 2 := by
  rw [project054_two, if_pos paired054_38, partner054_38, sgn054_38]
theorem proj0_slot_39 (x : Fin 48 → ℝ) : project054 0 x 39 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_39])]
theorem proj1_slot_39 (x : Fin 48 → ℝ) : project054 1 x 39 = x 39 := by
  rw [project054_one, if_neg (by simp [paired054_39])]
theorem proj2_slot_39 (x : Fin 48 → ℝ) : project054 2 x 39 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_39])]
theorem proj0_slot_40 (x : Fin 48 → ℝ) : project054 0 x 40 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_40])]
theorem proj1_slot_40 (x : Fin 48 → ℝ) : project054 1 x 40 = x 40 := by
  rw [project054_one, if_neg (by simp [paired054_40])]
theorem proj2_slot_40 (x : Fin 48 → ℝ) : project054 2 x 40 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_40])]
theorem proj0_slot_41 (x : Fin 48 → ℝ) : project054 0 x 41 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_41])]
theorem proj1_slot_41 (x : Fin 48 → ℝ) : project054 1 x 41 = x 41 := by
  rw [project054_one, if_neg (by simp [paired054_41])]
theorem proj2_slot_41 (x : Fin 48 → ℝ) : project054 2 x 41 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_41])]
theorem proj0_slot_42 (x : Fin 48 → ℝ) : project054 0 x 42 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_42])]
theorem proj1_slot_42 (x : Fin 48 → ℝ) : project054 1 x 42 = x 42 := by
  rw [project054_one, if_neg (by simp [paired054_42])]
theorem proj2_slot_42 (x : Fin 48 → ℝ) : project054 2 x 42 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_42])]
theorem proj0_slot_43 (x : Fin 48 → ℝ) : project054 0 x 43 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_43])]
theorem proj1_slot_43 (x : Fin 48 → ℝ) : project054 1 x 43 = x 43 := by
  rw [project054_one, if_neg (by simp [paired054_43])]
theorem proj2_slot_43 (x : Fin 48 → ℝ) : project054 2 x 43 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_43])]
theorem proj0_slot_44 (x : Fin 48 → ℝ) : project054 0 x 44 = 0 := by
  rw [project054_zero, if_neg (by simp [paired054_44])]
theorem proj1_slot_44 (x : Fin 48 → ℝ) : project054 1 x 44 = x 44 := by
  rw [project054_one, if_neg (by simp [paired054_44])]
theorem proj2_slot_44 (x : Fin 48 → ℝ) : project054 2 x 44 = 0 := by
  rw [project054_two, if_neg (by simp [paired054_44])]
theorem proj0_slot_45 (x : Fin 48 → ℝ) : project054 0 x 45 = (x 45 + (-1 : ℝ) * x 0) / 2 := by
  rw [project054_zero, if_pos paired054_45, partner054_45, sgn054_45]
theorem proj1_slot_45 (x : Fin 48 → ℝ) : project054 1 x 45 = 0 := by
  rw [project054_one, if_pos paired054_45]
theorem proj2_slot_45 (x : Fin 48 → ℝ) : project054 2 x 45 = (x 45 - (-1 : ℝ) * x 0) / 2 := by
  rw [project054_two, if_pos paired054_45, partner054_45, sgn054_45]
theorem proj0_slot_46 (x : Fin 48 → ℝ) : project054 0 x 46 = (x 46 + (-1 : ℝ) * x 1) / 2 := by
  rw [project054_zero, if_pos paired054_46, partner054_46, sgn054_46]
theorem proj1_slot_46 (x : Fin 48 → ℝ) : project054 1 x 46 = 0 := by
  rw [project054_one, if_pos paired054_46]
theorem proj2_slot_46 (x : Fin 48 → ℝ) : project054 2 x 46 = (x 46 - (-1 : ℝ) * x 1) / 2 := by
  rw [project054_two, if_pos paired054_46, partner054_46, sgn054_46]
theorem proj0_slot_47 (x : Fin 48 → ℝ) : project054 0 x 47 = (x 47 + (-1 : ℝ) * x 2) / 2 := by
  rw [project054_zero, if_pos paired054_47, partner054_47, sgn054_47]
theorem proj1_slot_47 (x : Fin 48 → ℝ) : project054 1 x 47 = 0 := by
  rw [project054_one, if_pos paired054_47]
theorem proj2_slot_47 (x : Fin 48 → ℝ) : project054 2 x 47 = (x 47 - (-1 : ℝ) * x 2) / 2 := by
  rw [project054_two, if_pos paired054_47, partner054_47, sgn054_47]

end KWMatrix062

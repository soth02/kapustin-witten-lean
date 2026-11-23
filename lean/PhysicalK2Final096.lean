/-
Packet 096 -- the finite assembly that carries the accepted 094/095 block signs
to EVERY physical vector.

This module is the parent join.  It is stated HYPOTHESIS-FIRST: the coordinate
family `col`, its surjective reconstruction `toOrig`, the block decomposition
`hsplit` and the fourteen restriction identities are explicit hypotheses, so the
module compiles independently of the lanes that discharge them.  Nothing here
assumes any sign: every sign used comes from the accepted
`KWHardK2094.hardK2_psd094_consumer`, `KWRemaining095.remaining2_psd095` and
`KWRemaining095.remaining4_psd095`.

The change of variables (`physForm096 h (toOrig y) = colForm096 ...`) is PROVED
here, not assumed; it is the step that turns column-basis nonnegativity into
nonnegativity for every real 48-vector.
-/
import PhysicalData096
import HardK2Final094
import RemainingFinal095

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPhysK2096

open Finset

/-! ### Reordering helpers for four-index finite sums -/

theorem sum3_rotate096 (g : Fin 48 → Fin 48 → Fin 48 → ℝ) :
    (∑ i : Fin 48, ∑ j : Fin 48, ∑ a : Fin 48, g i j a)
      = ∑ a : Fin 48, ∑ i : Fin 48, ∑ j : Fin 48, g i j a := by
  calc (∑ i : Fin 48, ∑ j : Fin 48, ∑ a : Fin 48, g i j a)
      = ∑ i : Fin 48, ∑ a : Fin 48, ∑ j : Fin 48, g i j a :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ a : Fin 48, ∑ i : Fin 48, ∑ j : Fin 48, g i j a := Finset.sum_comm

/-! ### The column-basis form -/

/-- `Kcol096 col h a b` is the `(a,b)` entry of `T48ᵀ Kphys2 T48`, with `col a`
the `a`-th column of `T48`. -/
noncomputable def Kcol096 (col : Fin 48 → Fin 48 → ℝ) (h : ℝ) (a b : Fin 48) : ℝ :=
  ∑ i : Fin 48, ∑ j : Fin 48, col a i * Kphys2_096 h i j * col b j

/-- The literal quadratic form in column coordinates. -/
noncomputable def colForm096 (col : Fin 48 → Fin 48 → ℝ) (h : ℝ) (y : Fin 48 → ℝ) : ℝ :=
  ∑ a : Fin 48, ∑ b : Fin 48, y a * Kcol096 col h a b * y b

/-- **Change of variables.**  If `toOrig y` is the literal column combination
`∑ a, col a i * y a`, then the physical form at `toOrig y` is the column form at
`y`.  Proved from scratch; no positivity, no hypothesis on `col`. -/
theorem physForm_toOrig096 (col : Fin 48 → Fin 48 → ℝ) (h : ℝ)
    (toOrig : (Fin 48 → ℝ) → Fin 48 → ℝ)
    (htoOrig : ∀ (y : Fin 48 → ℝ) (i : Fin 48), toOrig y i = ∑ a : Fin 48, col a i * y a)
    (y : Fin 48 → ℝ) :
    physForm096 h (toOrig y) = colForm096 col h y := by
  have hleft : ∀ (i j : Fin 48),
      toOrig y i * Kphys2_096 h i j * toOrig y j
        = ∑ a : Fin 48, ∑ b : Fin 48,
            (col a i * y a) * Kphys2_096 h i j * (col b j * y b) := by
    intro i j
    rw [htoOrig, htoOrig, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  have hexp : physForm096 h (toOrig y)
      = ∑ i : Fin 48, ∑ j : Fin 48, ∑ a : Fin 48, ∑ b : Fin 48,
          (col a i * y a) * Kphys2_096 h i j * (col b j * y b) := by
    simp only [physForm096]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hleft i j))
  have hcol : colForm096 col h y
      = ∑ a : Fin 48, ∑ b : Fin 48, ∑ i : Fin 48, ∑ j : Fin 48,
          (col a i * y a) * Kphys2_096 h i j * (col b j * y b) := by
    simp only [colForm096, Kcol096, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))))
  rw [hexp, hcol]
  -- reorder `∑ i ∑ j ∑ a ∑ b` into `∑ a ∑ b ∑ i ∑ j`
  have r1 : (∑ i : Fin 48, ∑ j : Fin 48, ∑ a : Fin 48, ∑ b : Fin 48,
              (col a i * y a) * Kphys2_096 h i j * (col b j * y b))
      = ∑ a : Fin 48, ∑ i : Fin 48, ∑ j : Fin 48, ∑ b : Fin 48,
              (col a i * y a) * Kphys2_096 h i j * (col b j * y b) :=
    sum3_rotate096 (fun i j a => ∑ b : Fin 48,
      (col a i * y a) * Kphys2_096 h i j * (col b j * y b))
  have r2 : ∀ a : Fin 48,
      (∑ i : Fin 48, ∑ j : Fin 48, ∑ b : Fin 48,
          (col a i * y a) * Kphys2_096 h i j * (col b j * y b))
        = ∑ b : Fin 48, ∑ i : Fin 48, ∑ j : Fin 48,
            (col a i * y a) * Kphys2_096 h i j * (col b j * y b) :=
    fun a => sum3_rotate096 (fun i j b =>
      (col a i * y a) * Kphys2_096 h i j * (col b j * y b))
  rw [r1]
  exact Finset.sum_congr rfl (fun a _ => r2 a)

/-! ### The frozen ordered slot lists -/

/-- `Fin 48` slot from a natural number. -/
noncomputable def sl096 (n : ℕ) : Fin 48 := ⟨n % 48, Nat.mod_lt _ (by norm_num)⟩

def hardIdx096 : ℕ → ℕ → ℕ
  | 0, 0 => 2  | 0, 1 => 3  | 0, 2 => 12 | 0, 3 => 28 | 0, 4 => 29 | 0, 5 => 38
  | 1, 0 => 4  | 1, 1 => 5  | 1, 2 => 14 | 1, 3 => 26 | 1, 4 => 27 | 1, 5 => 36
  | 2, 0 => 6  | 2, 1 => 16 | 2, 2 => 18 | 2, 3 => 31 | 2, 4 => 44 | 2, 5 => 46
  | 3, 0 => 7  | 3, 1 => 20 | 3, 2 => 22 | 3, 3 => 30 | 3, 4 => 40 | 3, 5 => 42
  | _, _ => 0

def pairIdx096 : ℕ → ℕ → ℕ
  | 0, 0 => 0  | 0, 1 => 25 | 1, 0 => 1  | 1, 1 => 24
  | 2, 0 => 8  | 2, 1 => 35 | 3, 0 => 9  | 3, 1 => 34
  | 4, 0 => 10 | 4, 1 => 33 | 5, 0 => 11 | 5, 1 => 32
  | 6, 0 => 13 | 6, 1 => 39 | 7, 0 => 15 | 7, 1 => 37
  | _, _ => 0

def quartIdx096 : ℕ → ℕ → ℕ
  | 0, 0 => 17 | 0, 1 => 19 | 0, 2 => 45 | 0, 3 => 47
  | 1, 0 => 21 | 1, 1 => 23 | 1, 2 => 41 | 1, 3 => 43
  | _, _ => 0

noncomputable def hardSlot096 (b : Fin 4) (i : Fin 6) : Fin 48 := sl096 (hardIdx096 b.val i.val)
noncomputable def pairSlot096 (b : Fin 8) (i : Fin 2) : Fin 48 := sl096 (pairIdx096 b.val i.val)
noncomputable def quartSlot096 (b : Fin 2) (i : Fin 4) : Fin 48 := sl096 (quartIdx096 b.val i.val)

/-- The frozen ordered hard slot lists are exactly the accepted `slots094`. -/
theorem hardSlot096_spec :
    (hardIdx096 0 0, hardIdx096 0 1, hardIdx096 0 2, hardIdx096 0 3, hardIdx096 0 4,
     hardIdx096 0 5) = (2, 3, 12, 28, 29, 38) ∧
    (hardIdx096 1 0, hardIdx096 1 1, hardIdx096 1 2, hardIdx096 1 3, hardIdx096 1 4,
     hardIdx096 1 5) = (4, 5, 14, 26, 27, 36) ∧
    (hardIdx096 2 0, hardIdx096 2 1, hardIdx096 2 2, hardIdx096 2 3, hardIdx096 2 4,
     hardIdx096 2 5) = (6, 16, 18, 31, 44, 46) ∧
    (hardIdx096 3 0, hardIdx096 3 1, hardIdx096 3 2, hardIdx096 3 3, hardIdx096 3 4,
     hardIdx096 3 5) = (7, 20, 22, 30, 40, 42) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### The join -/

/-- **P096 (conditional form).**  Every hypothesis below is a finite identity
about the ACTUAL matrix `Kphys2_096`; none of them is a positivity assumption.
The conclusion holds for every real 48-vector at every interior height. -/
theorem physicalK2_nonneg096_of
    (col : Fin 48 → Fin 48 → ℝ) (toOrig : (Fin 48 → ℝ) → Fin 48 → ℝ)
    (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (htoOrig : ∀ (y : Fin 48 → ℝ) (i : Fin 48), toOrig y i = ∑ a : Fin 48, col a i * y a)
    (hsurj : ∀ z : Fin 48 → ℝ, ∃ y : Fin 48 → ℝ, toOrig y = z)
    (hsplit : ∀ y : Fin 48 → ℝ, colForm096 col h y
      = (∑ b : Fin 4, ∑ i : Fin 6, ∑ j : Fin 6,
            y (hardSlot096 b i) * Kcol096 col h (hardSlot096 b i) (hardSlot096 b j)
              * y (hardSlot096 b j))
        + (∑ b : Fin 8, ∑ i : Fin 2, ∑ j : Fin 2,
            y (pairSlot096 b i) * Kcol096 col h (pairSlot096 b i) (pairSlot096 b j)
              * y (pairSlot096 b j))
        + (∑ b : Fin 2, ∑ i : Fin 4, ∑ j : Fin 4,
            y (quartSlot096 b i) * Kcol096 col h (quartSlot096 b i) (quartSlot096 b j)
              * y (quartSlot096 b j)))
    (hhard : ∀ (b : Fin 4) (i j : Fin 6),
      Kcol096 col h (hardSlot096 b i) (hardSlot096 b j) = KWHardK2094.K2block094 b h i j)
    (hpair : ∀ (b : Fin 8) (i j : Fin 2),
      Kcol096 col h (pairSlot096 b i) (pairSlot096 b j) = KWRemaining095.K2pair095 b h i j)
    (hquart : ∀ (b : Fin 2) (i j : Fin 4),
      Kcol096 col h (quartSlot096 b i) (quartSlot096 b j) = KWRemaining095.K2quartet095 b h i j)
    (z : Fin 48 → ℝ) :
    0 ≤ physForm096 h z := by
  obtain ⟨y, hy⟩ := hsurj z
  rw [← hy, physForm_toOrig096 col h toOrig htoOrig y, hsplit y]
  have hA : 0 ≤ ∑ b : Fin 4, ∑ i : Fin 6, ∑ j : Fin 6,
      y (hardSlot096 b i) * Kcol096 col h (hardSlot096 b i) (hardSlot096 b j)
        * y (hardSlot096 b j) := by
    refine Finset.sum_nonneg (fun b _ => ?_)
    have := KWHardK2094.hardK2_psd094_consumer b h h0 h1 (fun i => y (hardSlot096 b i))
    simpa only [hhard b] using this
  have hB : 0 ≤ ∑ b : Fin 8, ∑ i : Fin 2, ∑ j : Fin 2,
      y (pairSlot096 b i) * Kcol096 col h (pairSlot096 b i) (pairSlot096 b j)
        * y (pairSlot096 b j) := by
    refine Finset.sum_nonneg (fun b _ => ?_)
    have := KWRemaining095.remaining2_psd095 b h h0 h1 (fun i => y (pairSlot096 b i))
    simpa only [hpair b] using this
  have hC : 0 ≤ ∑ b : Fin 2, ∑ i : Fin 4, ∑ j : Fin 4,
      y (quartSlot096 b i) * Kcol096 col h (quartSlot096 b i) (quartSlot096 b j)
        * y (quartSlot096 b j) := by
    refine Finset.sum_nonneg (fun b _ => ?_)
    have := KWRemaining095.remaining4_psd095 b h h0 h1 (fun i => y (quartSlot096 b i))
    simpa only [hquart b] using this
  linarith

end KWPhysK2096

/-
Packet 096, lane C -- coordinate transport and finite block assembly.

The frozen 096 column system T48 (8 single columns e0,e21,e3,e9,e6,e12,e18,e15
then the 8 unnormalised plus/minus pairs, doubled as diag(T24,T24)) is LITERALLY
the accepted `KWMatrix062.column062` table.  That identification is proved here
entrywise on the declared support (`col096_support`) and by the sparsity of the
first column block, so the accepted inverse theorems of 062 may be reused
instead of redoing an integer-inverse exercise.

Nothing in this file depends on the derivative lanes; it is stated for an
ARBITRARY matrix `K : Fin 48 → Fin 48 → ℝ`.
-/
import PhysicalData096
import Coordinates062
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace KWCoords096

open Finset KWMatrix062

/-! ### The column-basis matrix `Kc = T48ᵀ K T48` -/

/-- `Kc096 K a b` is the `(a,b)` entry of `T48ᵀ K T48` for the frozen columns. -/
noncomputable def Kc096 (K : Fin 48 → Fin 48 → ℝ) (a b : Fin 48) : ℝ :=
  ∑ i : Fin 48, ∑ j : Fin 48, column062 a i * K i j * column062 b j

/-- Reordering a quadruple finite sum. -/
theorem sum4_swap096 (F : Fin 48 → Fin 48 → Fin 48 → Fin 48 → ℝ) :
    ∑ i : Fin 48, ∑ j : Fin 48, ∑ a : Fin 48, ∑ b : Fin 48, F i j a b
      = ∑ a : Fin 48, ∑ b : Fin 48, ∑ i : Fin 48, ∑ j : Fin 48, F i j a b := by
  calc ∑ i : Fin 48, ∑ j : Fin 48, ∑ a : Fin 48, ∑ b : Fin 48, F i j a b
      = ∑ i : Fin 48, ∑ a : Fin 48, ∑ j : Fin 48, ∑ b : Fin 48, F i j a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Fin 48, ∑ i : Fin 48, ∑ j : Fin 48, ∑ b : Fin 48, F i j a b :=
        Finset.sum_comm
    _ = ∑ a : Fin 48, ∑ i : Fin 48, ∑ b : Fin 48, ∑ j : Fin 48, F i j a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Fin 48, ∑ b : Fin 48, ∑ i : Fin 48, ∑ j : Fin 48, F i j a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **Change of variables.**  The physical quadratic form of `K` at the original
vector `toOriginal062 y` equals the column-basis quadratic form of `Kc096 K` at
`y`.  This is the step that carries block signs to physical vectors; it uses no
positivity and no property of `K`. -/
theorem quad_transport096 (K : Fin 48 → Fin 48 → ℝ) (y : Fin 48 → ℝ) :
    ∑ i : Fin 48, ∑ j : Fin 48,
        toOriginal062 y i * K i j * toOriginal062 y j
      = ∑ a : Fin 48, ∑ b : Fin 48, y a * Kc096 K a b * y b := by
  have h1 : ∀ i j : Fin 48,
      toOriginal062 y i * K i j * toOriginal062 y j
        = ∑ a : Fin 48, ∑ b : Fin 48,
            column062 a i * y a * (K i j) * (column062 b j * y b) := by
    intro i j
    simp only [toOriginal062, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have h2 : ∀ a b : Fin 48, y a * Kc096 K a b * y b
      = ∑ i : Fin 48, ∑ j : Fin 48,
          column062 a i * y a * (K i j) * (column062 b j * y b) := by
    intro a b
    simp only [Kc096, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h1, h2]
  exact sum4_swap096 _

/-- Every physical vector is `toOriginal062` of its coordinates: the frozen
column system is onto, by the ACCEPTED 062 inverse (not by positivity). -/
theorem toOriginal_surj096 (z : Fin 48 → ℝ) : ∃ y : Fin 48 → ℝ, toOriginal062 y = z :=
  ⟨toCoordinates062 z, toOriginal_toCoordinates062 z⟩

/-- **Transport consumer.**  If the column-basis form of `K` is nonnegative for
every coordinate vector, then the physical form of `K` is nonnegative for every
physical vector. -/
theorem physical_nonneg_of_col096 (K : Fin 48 → Fin 48 → ℝ)
    (hcol : ∀ y : Fin 48 → ℝ, 0 ≤ ∑ a : Fin 48, ∑ b : Fin 48, y a * Kc096 K a b * y b)
    (z : Fin 48 → ℝ) :
    0 ≤ ∑ i : Fin 48, ∑ j : Fin 48, z i * K i j * z j := by
  obtain ⟨y, hy⟩ := toOriginal_surj096 z
  rw [← hy, quad_transport096]
  exact hcol y

/-! ### Block-diagonal collapse -/

/-- The coordinates carried by block `p` of a partition. -/
noncomputable def blockFin096 (part : Fin 48 → Fin 14) (p : Fin 14) : Finset (Fin 48) :=
  Finset.univ.filter (fun a => part a = p)

/-- With all cross-block entries vanishing, the full column-basis form is the
sum of the fourteen restricted forms. -/
theorem col_form_block_sum096 (K : Fin 48 → Fin 48 → ℝ) (part : Fin 48 → Fin 14)
    (hcross : ∀ a b : Fin 48, part a ≠ part b → Kc096 K a b = 0) (y : Fin 48 → ℝ) :
    ∑ a : Fin 48, ∑ b : Fin 48, y a * Kc096 K a b * y b
      = ∑ p : Fin 14, ∑ a ∈ blockFin096 part p, ∑ b ∈ blockFin096 part p,
          y a * Kc096 K a b * y b := by
  have inner : ∀ p : Fin 14, ∀ a ∈ blockFin096 part p,
      ∑ b : Fin 48, y a * Kc096 K a b * y b
        = ∑ b ∈ blockFin096 part p, y a * Kc096 K a b * y b := by
    intro p a ha
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro b _ hb
    have hpb : part b ≠ p := by
      simpa [blockFin096, Finset.mem_filter] using hb
    have hpa : part a = p := by
      simpa [blockFin096, Finset.mem_filter] using ha
    have : Kc096 K a b = 0 := hcross a b (by rw [hpa]; exact fun hc => hpb hc.symm)
    rw [this]; ring
  calc ∑ a : Fin 48, ∑ b : Fin 48, y a * Kc096 K a b * y b
      = ∑ p : Fin 14, ∑ a ∈ blockFin096 part p, ∑ b : Fin 48, y a * Kc096 K a b * y b := by
        rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin 48))) (g := part)
          (f := fun a => ∑ b : Fin 48, y a * Kc096 K a b * y b)]
        rfl
    _ = ∑ p : Fin 14, ∑ a ∈ blockFin096 part p, ∑ b ∈ blockFin096 part p,
          y a * Kc096 K a b * y b :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a ha => inner p a ha

/-- **Full finite assembly.**  Cross-block vanishing plus nonnegativity of each
of the fourteen restricted forms gives physical nonnegativity at every vector. -/
theorem physical_nonneg_of_blocks096 (K : Fin 48 → Fin 48 → ℝ) (part : Fin 48 → Fin 14)
    (hcross : ∀ a b : Fin 48, part a ≠ part b → Kc096 K a b = 0)
    (hblocks : ∀ (y : Fin 48 → ℝ) (p : Fin 14),
      0 ≤ ∑ a ∈ blockFin096 part p, ∑ b ∈ blockFin096 part p, y a * Kc096 K a b * y b)
    (z : Fin 48 → ℝ) :
    0 ≤ ∑ i : Fin 48, ∑ j : Fin 48, z i * K i j * z j := by
  refine physical_nonneg_of_col096 K (fun y => ?_) z
  rw [col_form_block_sum096 K part hcross y]
  exact Finset.sum_nonneg fun p _ => hblocks y p

/-! ### Literal identification of the frozen T48 column list -/

/-- **Column identification.**  The accepted `KWMatrix062.column062` table takes
exactly the frozen 096 values on the declared support: columns `0..7` are the
single vectors `e0,e21,e3,e9,e6,e12,e18,e15`; columns `8..23` are the
unnormalised pairs `e_a + sg e_b`, `e_a - sg e_b` for
`(a,b,sg) = (1,23,1),(2,22,1),(17,19,-1),(16,20,1),(4,8,1),(10,14,-1),(5,7,-1),(11,13,1)`;
and columns `24..47` repeat the same table shifted by 24, i.e. `T48 = diag(T24,T24)`.
All 80 declared nonzero entries are checked literally. -/
theorem col096_support :
      column062 0 0 = (1 : ℝ) ∧
      column062 1 21 = (1 : ℝ) ∧
      column062 2 3 = (1 : ℝ) ∧
      column062 3 9 = (1 : ℝ) ∧
      column062 4 6 = (1 : ℝ) ∧
      column062 5 12 = (1 : ℝ) ∧
      column062 6 18 = (1 : ℝ) ∧
      column062 7 15 = (1 : ℝ) ∧
      column062 8 1 = (1 : ℝ) ∧
      column062 8 23 = (1 : ℝ) ∧
      column062 9 1 = (1 : ℝ) ∧
      column062 9 23 = (-1 : ℝ) ∧
      column062 10 2 = (1 : ℝ) ∧
      column062 10 22 = (1 : ℝ) ∧
      column062 11 2 = (1 : ℝ) ∧
      column062 11 22 = (-1 : ℝ) ∧
      column062 12 17 = (1 : ℝ) ∧
      column062 12 19 = (-1 : ℝ) ∧
      column062 13 17 = (1 : ℝ) ∧
      column062 13 19 = (1 : ℝ) ∧
      column062 14 16 = (1 : ℝ) ∧
      column062 14 20 = (1 : ℝ) ∧
      column062 15 16 = (1 : ℝ) ∧
      column062 15 20 = (-1 : ℝ) ∧
      column062 16 4 = (1 : ℝ) ∧
      column062 16 8 = (1 : ℝ) ∧
      column062 17 4 = (1 : ℝ) ∧
      column062 17 8 = (-1 : ℝ) ∧
      column062 18 10 = (1 : ℝ) ∧
      column062 18 14 = (-1 : ℝ) ∧
      column062 19 10 = (1 : ℝ) ∧
      column062 19 14 = (1 : ℝ) ∧
      column062 20 5 = (1 : ℝ) ∧
      column062 20 7 = (-1 : ℝ) ∧
      column062 21 5 = (1 : ℝ) ∧
      column062 21 7 = (1 : ℝ) ∧
      column062 22 11 = (1 : ℝ) ∧
      column062 22 13 = (1 : ℝ) ∧
      column062 23 11 = (1 : ℝ) ∧
      column062 23 13 = (-1 : ℝ) ∧
      column062 24 24 = (1 : ℝ) ∧
      column062 25 45 = (1 : ℝ) ∧
      column062 26 27 = (1 : ℝ) ∧
      column062 27 33 = (1 : ℝ) ∧
      column062 28 30 = (1 : ℝ) ∧
      column062 29 36 = (1 : ℝ) ∧
      column062 30 42 = (1 : ℝ) ∧
      column062 31 39 = (1 : ℝ) ∧
      column062 32 25 = (1 : ℝ) ∧
      column062 32 47 = (1 : ℝ) ∧
      column062 33 25 = (1 : ℝ) ∧
      column062 33 47 = (-1 : ℝ) ∧
      column062 34 26 = (1 : ℝ) ∧
      column062 34 46 = (1 : ℝ) ∧
      column062 35 26 = (1 : ℝ) ∧
      column062 35 46 = (-1 : ℝ) ∧
      column062 36 41 = (1 : ℝ) ∧
      column062 36 43 = (-1 : ℝ) ∧
      column062 37 41 = (1 : ℝ) ∧
      column062 37 43 = (1 : ℝ) ∧
      column062 38 40 = (1 : ℝ) ∧
      column062 38 44 = (1 : ℝ) ∧
      column062 39 40 = (1 : ℝ) ∧
      column062 39 44 = (-1 : ℝ) ∧
      column062 40 28 = (1 : ℝ) ∧
      column062 40 32 = (1 : ℝ) ∧
      column062 41 28 = (1 : ℝ) ∧
      column062 41 32 = (-1 : ℝ) ∧
      column062 42 34 = (1 : ℝ) ∧
      column062 42 38 = (-1 : ℝ) ∧
      column062 43 34 = (1 : ℝ) ∧
      column062 43 38 = (1 : ℝ) ∧
      column062 44 29 = (1 : ℝ) ∧
      column062 44 31 = (-1 : ℝ) ∧
      column062 45 29 = (1 : ℝ) ∧
      column062 45 31 = (1 : ℝ) ∧
      column062 46 35 = (1 : ℝ) ∧
      column062 46 37 = (1 : ℝ) ∧
      column062 47 35 = (1 : ℝ) ∧
      column062 47 37 = (-1 : ℝ) := by
  norm_num [column062] <;> decide

/-! ### The real (unnormalised) Gram weights -/

/-- **Gram diagonal.**  The frozen columns are NOT orthonormal: the eight single
columns of each half have squared length 1 and the thirty-two combination
columns have squared length 2.  This is exactly the accepted `gram062` weight,
so the change of basis must carry it and cannot be treated as an isometry. -/
theorem gram096_diag : ∀ a : Fin 48,
    (∑ i : Fin 48, column062 a i * column062 a i) = gram062 a := by
  intro a
  fin_cases a <;>
    simp [column062, gram062, Fin.sum_univ_succ] <;> norm_num

/-! ### The accepted fourteen-block partition -/

set_option maxHeartbeats 4000000 in
/-- **Partition identification.**  The fibres of the accepted `blockOf062` map are
exactly the accepted ordered block sets `blockSet062`.  Index convention: hard
6-slot blocks are `0,1,2,3`; the two 4-slot quartets are `4,5`; the eight 2-slot
pairs are `6,7,8,9,10,11,12,13`. -/
theorem blockFin_eq_blockSet096 (p : Fin 14) :
    blockFin096 blockOf062 p = blockSet062 p := by
  fin_cases p <;> decide

set_option maxHeartbeats 4000000 in
/-- Exhaustive coverage: every column coordinate lies in exactly one of the
fourteen accepted blocks (a kernel finite-index statement, not a stored flag). -/
theorem block_cover096 (a : Fin 48) : ∃! p : Fin 14, a ∈ blockSet062 p := by
  refine ⟨blockOf062 a, ?_, ?_⟩
  · show a ∈ blockSet062 (blockOf062 a)
    rw [← blockFin_eq_blockSet096 (blockOf062 a)]
    simp only [blockFin096, Finset.mem_filter, Finset.mem_univ, true_and]
  · intro q hq
    replace hq : a ∈ blockSet062 q := hq
    rw [← blockFin_eq_blockSet096 q] at hq
    simp only [blockFin096, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact hq.symm

end KWCoords096

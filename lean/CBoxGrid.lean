import CPhysicalSlice
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Axis-parallel boxes and the finite grid that tiles one

The interior region of the physical half-ball above a positive height is an
**actual closed box** in the supremum norm: `‖z‖ ≤ R` is `|z j| ≤ R` for every
coordinate, and `δ ≤ z 2` cuts the height interval down to `[δ, R]`.  This
file develops only what the finite-rank approximation needs:

* `box a b` — the half-open axis-parallel box, its measurability and volume;
* `cell lo t m c` — the `m ^ 3` congruent cells of side vector `t`;
* the two combinatorial facts that make cell averages a partition of unity:
  distinct cells are **disjoint**, and the cells **cover** the big half-open
  box exactly (the covering direction is the floor construction, not an
  assumption);
* the null difference between the closed and the half-open box, so that
  integrals over the actual closed region may be computed cell by cell.
-/

noncomputable section
namespace KWCBoxGrid

open KWA3StaticSlices MeasureTheory Set
open scoped ENNReal

/-! ## Half-open and closed axis-parallel boxes -/

/-- The half-open axis-parallel box `∏ⱼ [a j, b j)`. -/
def box (a b : SpatialPoint) : Set SpatialPoint := Set.univ.pi (fun j => Set.Ico (a j) (b j))

/-- The closed axis-parallel box `∏ⱼ [a j, b j]`. -/
def closedBox (a b : SpatialPoint) : Set SpatialPoint :=
  Set.univ.pi (fun j => Set.Icc (a j) (b j))

theorem mem_box {a b z : SpatialPoint} : z ∈ box a b ↔ ∀ j, a j ≤ z j ∧ z j < b j := by
  simp only [box, Set.mem_univ_pi, Set.mem_Ico]

theorem mem_closedBox {a b z : SpatialPoint} :
    z ∈ closedBox a b ↔ ∀ j, a j ≤ z j ∧ z j ≤ b j := by
  simp only [closedBox, Set.mem_univ_pi, Set.mem_Icc]

theorem box_subset_closedBox (a b : SpatialPoint) : box a b ⊆ closedBox a b := by
  intro z hz
  exact mem_closedBox.mpr fun j => ⟨(mem_box.mp hz j).1, le_of_lt (mem_box.mp hz j).2⟩

theorem measurableSet_box (a b : SpatialPoint) : MeasurableSet (box a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem measurableSet_closedBox (a b : SpatialPoint) : MeasurableSet (closedBox a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem volume_box (a b : SpatialPoint) :
    volume (box a b) = ∏ j, ENNReal.ofReal (b j - a j) := by
  rw [box, volume_pi_pi]
  simp [Real.volume_Ico]

theorem volume_closedBox (a b : SpatialPoint) :
    volume (closedBox a b) = ∏ j, ENNReal.ofReal (b j - a j) := by
  rw [closedBox, volume_pi_pi]
  simp [Real.volume_Icc]

theorem volume_box_lt_top (a b : SpatialPoint) : volume (box a b) < ⊤ := by
  rw [volume_box]
  exact ENNReal.prod_lt_top fun j _ => ENNReal.ofReal_lt_top

theorem volume_closedBox_lt_top (a b : SpatialPoint) : volume (closedBox a b) < ⊤ := by
  rw [volume_closedBox]
  exact ENNReal.prod_lt_top fun j _ => ENNReal.ofReal_lt_top

/-- **The closed box differs from the half-open box by a null set.**  Both have
the same finite volume, so the upper faces carry no mass. -/
theorem volume_closedBox_diff_box (a b : SpatialPoint) :
    volume (closedBox a b \ box a b) = 0 := by
  have hsub := box_subset_closedBox a b
  have hne : volume (box a b) ≠ ⊤ := (volume_box_lt_top a b).ne
  rw [measure_diff hsub (measurableSet_box a b).nullMeasurableSet hne,
    volume_closedBox, volume_box]
  exact tsub_self _

theorem volume_box_pos {a b : SpatialPoint} (h : ∀ j, a j < b j) : 0 < volume (box a b) := by
  rw [volume_box, pos_iff_ne_zero, Ne, Finset.prod_eq_zero_iff]
  push_neg
  intro j _
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact sub_pos.mpr (h j)

/-- The real volume of a half-open box is the product of its side lengths. -/
theorem volume_box_toReal {a b : SpatialPoint} (h : ∀ j, a j ≤ b j) :
    (volume (box a b)).toReal = ∏ j, (b j - a j) := by
  rw [volume_box, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (h j))

/-! ## The finite grid of congruent cells -/

variable (lo t : SpatialPoint) (m : ℕ)

/-- Lower corner of the cell with multi-index `c`. -/
def cellLo (c : Fin 3 → Fin m) : SpatialPoint := fun j => lo j + ((c j : ℕ) : ℝ) * t j

/-- Upper corner of the cell with multi-index `c`. -/
def cellHi (c : Fin 3 → Fin m) : SpatialPoint := fun j => lo j + (((c j : ℕ) : ℝ) + 1) * t j

/-- The cell with multi-index `c`: a half-open box of side vector `t`. -/
def cell (c : Fin 3 → Fin m) : Set SpatialPoint := box (cellLo lo t m c) (cellHi lo t m c)

/-- The big half-open box that the `m ^ 3` cells tile. -/
def gridHi : SpatialPoint := fun j => lo j + (m : ℝ) * t j

variable {lo t m}

theorem cellSide (c : Fin 3 → Fin m) (j : Fin 3) :
    cellHi lo t m c j - cellLo lo t m c j = t j := by
  simp only [cellHi, cellLo]
  ring

theorem measurableSet_cell (c : Fin 3 → Fin m) : MeasurableSet (cell lo t m c) :=
  measurableSet_box _ _

theorem volume_cell_toReal (ht : ∀ j, 0 ≤ t j) (c : Fin 3 → Fin m) :
    (volume (cell lo t m c)).toReal = ∏ j, t j := by
  rw [cell, volume_box_toReal (fun j => by
    have := ht j
    simp only [cellLo, cellHi]
    nlinarith [this])]
  exact Finset.prod_congr rfl fun j _ => cellSide c j

theorem volume_cell_pos (ht : ∀ j, 0 < t j) (c : Fin 3 → Fin m) :
    0 < volume (cell lo t m c) := by
  apply volume_box_pos
  intro j
  have := ht j
  simp only [cellLo, cellHi]
  nlinarith [this]

/-- **Distinct cells are disjoint.** -/
theorem cell_disjoint (ht : ∀ j, 0 ≤ t j) {c c' : Fin 3 → Fin m} (h : c ≠ c') :
    Disjoint (cell lo t m c) (cell lo t m c') := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  have h1 := mem_box.mp hz j
  have h2 := mem_box.mp hz' j
  simp only [cellLo, cellHi] at h1 h2
  rcases lt_or_gt_of_ne (fun hc : (c j : ℕ) = (c' j : ℕ) => hj (Fin.ext hc)) with hlt | hlt
  · have hle : (((c j : ℕ) : ℝ) + 1) ≤ ((c' j : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [ht j, h1.2, h2.1]
  · have hle : (((c' j : ℕ) : ℝ) + 1) ≤ ((c j : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [ht j, h2.2, h1.1]

/-- **The cells cover the big half-open box exactly.**  The `⊇` direction is the
floor construction: the multi-index of `z` is `⌊(z j - lo j) / t j⌋`. -/
theorem iUnion_cell (ht : ∀ j, 0 < t j) :
    (⋃ c : Fin 3 → Fin m, cell lo t m c) = box lo (gridHi lo t m) := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hz
    refine mem_box.mpr fun j => ?_
    have h := mem_box.mp hc j
    simp only [cellLo, cellHi, gridHi] at h ⊢
    have hcm : (((c j : ℕ) : ℝ) + 1) ≤ (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (c j).isLt
    constructor
    · nlinarith [(ht j).le, Nat.cast_nonneg (α := ℝ) (c j : ℕ), h.1]
    · nlinarith [(ht j).le, h.2]
  · intro z hz
    have hb := mem_box.mp hz
    have hk : ∀ j : Fin 3, ⌊(z j - lo j) / t j⌋₊ < m := by
      intro j
      have h := hb j
      simp only [gridHi] at h
      have hnn : 0 ≤ (z j - lo j) / t j := div_nonneg (by linarith [h.1]) (ht j).le
      rw [Nat.floor_lt hnn]
      rw [div_lt_iff₀ (ht j)]
      linarith [h.2]
    refine Set.mem_iUnion.mpr ⟨fun j => ⟨⌊(z j - lo j) / t j⌋₊, hk j⟩, ?_⟩
    refine mem_box.mpr fun j => ?_
    have h := hb j
    have hnn : 0 ≤ (z j - lo j) / t j := div_nonneg (by linarith [h.1]) (ht j).le
    have hfl : (⌊(z j - lo j) / t j⌋₊ : ℝ) ≤ (z j - lo j) / t j := Nat.floor_le hnn
    have hfu : (z j - lo j) / t j < (⌊(z j - lo j) / t j⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    simp only [cellLo, cellHi]
    constructor
    · have := (mul_le_mul_of_nonneg_right hfl (ht j).le)
      rw [div_mul_cancel₀ _ (ne_of_gt (ht j))] at this
      linarith
    · have := (mul_lt_mul_of_pos_right hfu (ht j))
      rw [div_mul_cancel₀ _ (ne_of_gt (ht j))] at this
      linarith

end KWCBoxGrid

#print axioms KWCBoxGrid.volume_closedBox_diff_box
#print axioms KWCBoxGrid.cell_disjoint
#print axioms KWCBoxGrid.iUnion_cell

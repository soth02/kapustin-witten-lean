import PhysicalPairCoefficient
import Mathlib.Data.List.Perm.Basic

/-! Permutation and position bridges for finite root lists. Erasure uses indices,
not values, so equal centers at different positions remain distinct occurrences.
The coefficient still uses independent-radius derivatives with other factors fixed. -/
noncomputable section
namespace KWRootPairIndexing
open KWPolarizedWeight KWPhysicalPairCoefficient KWGeometryBounds

/-- Reordering a root list leaves its physical product weight unchanged. -/
theorem physicalWeight_perm {a b : List (ℝ × ℝ)} (h : a.Perm b)
    (x w y t : ℝ) : physicalWeight a x w y t = physicalWeight b x w y t := by
  unfold physicalWeight productWeight
  exact ((h.map _).map _).prod_eq

/-- Reordering a root list leaves its actual integral amplitude unchanged. -/
theorem fullAmplitude_perm {a b : List (ℝ × ℝ)} (h : a.Perm b)
    (x w y : ℝ) : fullAmplitude a x w y = fullAmplitude b x w y := by
  unfold fullAmplitude
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  exact physicalWeight_perm h x w y t

/-- Erase the larger position first so the smaller position keeps its index. -/
def remainingAt {α : Type*} (l : List α) (i j : ℕ) : List α :=
  (l.eraseIdx (max i j)).eraseIdx (min i j)

private theorem ordered_positions_to_front {α : Type*} (l : List α)
    (i j : Fin l.length) (hij : i.val < j.val) :
    (l[i.val] :: l[j.val] :: (l.eraseIdx j.val).eraseIdx i.val).Perm l := by
  have hi : i.val < (l.eraseIdx j.val).length := by
    rw [List.length_eraseIdx_of_lt j.isLt]
    omega
  have hp := List.getElem_cons_eraseIdx_perm (l := l.eraseIdx j.val) hi
  rw [List.getElem_eraseIdx_of_lt hi hij] at hp
  exact (List.Perm.swap _ _ _).trans
    ((hp.cons l[j.val]).trans (List.getElem_cons_eraseIdx_perm j.isLt))

/-- Any two distinct positions can be moved to the front without erasing by value. -/
theorem positions_to_front {α : Type*} (l : List α) (i j : Fin l.length)
    (hne : i ≠ j) :
    (l[i.val] :: l[j.val] :: remainingAt l i.val j.val).Perm l := by
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hv with hij | hji
  · simpa only [remainingAt, max_eq_right (le_of_lt hij), min_eq_left (le_of_lt hij)] using
      ordered_positions_to_front l i j hij
  · have h := ordered_positions_to_front l j i hji
    have hs := (List.Perm.swap _ _ _).trans h
    simpa only [remainingAt, max_eq_left (le_of_lt hji), min_eq_right (le_of_lt hji)] using hs

/-- Exactly two occurrences are removed, regardless of whether their values agree. -/
theorem remainingAt_length {α : Type*} (l : List α) (i j : Fin l.length)
    (hne : i ≠ j) : (remainingAt l i.val j.val).length + 2 = l.length := by
  have h := (positions_to_front l i j hne).length_eq
  simpa only [List.length_cons, Nat.add_assoc] using h

/-- The pair integral at arbitrary distinguished positions is the full amplitude. -/
theorem pairAmplitude_eq_full_at (centers : List (ℝ × ℝ))
    (i j : Fin centers.length) (hne : i ≠ j) (x w y : ℝ) :
    pairAmplitude (remainingAt centers i.val j.val) x w y
      (radius x w y centers[i.val].1 centers[i.val].2)
      (radius x w y centers[j.val].1 centers[j.val].2) =
      fullAmplitude centers x w y := by
  rw [pairAmplitude_eq_full]
  exact fullAmplitude_perm (positions_to_front centers i j hne) x w y

/-- Each coefficient selected by two distinct positions is strictly positive. -/
theorem coefficient_positive_at (centers : List (ℝ × ℝ))
    (i j : Fin centers.length) (_hne : i ≠ j) (x w y : ℝ) (hy : 0 < y) :
    0 < coefficient (remainingAt centers i.val j.val) x w y
      (radius x w y centers[i.val].1 centers[i.val].2)
      (radius x w y centers[j.val].1 centers[j.val].2) := by
  exact physical_coefficient_positive _ x w y _ _ _ _ hy

#print axioms physicalWeight_perm
#print axioms fullAmplitude_perm
#print axioms positions_to_front
#print axioms remainingAt_length
#print axioms pairAmplitude_eq_full_at
#print axioms coefficient_positive_at
end KWRootPairIndexing

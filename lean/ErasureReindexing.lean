import RootPairIndexing
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! Reindexing after position erasure, including the actual surviving value
and double-erased list. Equal list values are never erased by value. -/
noncomputable section
open scoped BigOperators
namespace KWErasureReindexing
open KWRootPairIndexing
variable {α β : Type*}

/-- Original position corresponding to an index after one erasure. -/
def skipIndex (l : List α) (i : Fin l.length)
    (k : Fin (l.eraseIdx i.val).length) : Fin l.length :=
  ⟨if k.val < i.val then k.val else k.val+1, by
    have hk := k.isLt
    have hlen := List.length_eraseIdx_of_lt i.isLt
    split <;> omega⟩

theorem skipIndex_ne (l : List α) (i : Fin l.length)
    (k : Fin (l.eraseIdx i.val).length) : skipIndex l i k ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  dsimp only [skipIndex] at hval
  split at hval <;> omega

theorem surviving_value (l : List α) (i : Fin l.length)
    (k : Fin (l.eraseIdx i.val).length) :
    (l.eraseIdx i.val)[k.val] = l[(skipIndex l i k).val] := by
  rw [List.getElem_eraseIdx]
  dsimp only [skipIndex]
  split <;> rfl

/-- Erase a lower position before a later one, adjusting the later original index. -/
theorem eraseIdx_comm_of_le (l : List α) (i k : ℕ) (hik : i ≤ k) :
    (l.eraseIdx i).eraseIdx k = (l.eraseIdx (k+1)).eraseIdx i := by
  induction l generalizing i k with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases k with
      | zero => omega
      | succ k => simpa using ih i k (by omega)

theorem double_erasure (l : List α) (i : Fin l.length)
    (k : Fin (l.eraseIdx i.val).length) :
    (l.eraseIdx i.val).eraseIdx k.val = remainingAt l i.val (skipIndex l i k).val := by
  dsimp only [remainingAt, skipIndex]
  split
  · rename_i h
    rw [max_eq_left (by omega), min_eq_right (by omega)]
  · rename_i h
    rw [max_eq_right (by omega), min_eq_left (by omega)]
    exact eraseIdx_comm_of_le l i.val k.val (by omega)

/-- The surviving indices biject with all original positions except the erased one. -/
theorem sum_skipIndex [AddCommMonoid β] (l : List α) (i : Fin l.length)
    (F : Fin l.length → β) :
    (∑ k : Fin (l.eraseIdx i.val).length, F (skipIndex l i k)) =
      ∑ j ∈ Finset.univ.erase i, F j := by
  classical
  apply Finset.sum_bij (fun k _ => skipIndex l i k)
  · intro k _
    simp [skipIndex_ne]
  · intro k _ m _ h
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp only [skipIndex] at hv
    split at hv <;> split at hv <;> omega
  · intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
    let k : Fin (l.eraseIdx i.val).length :=
      ⟨if j.val < i.val then j.val else j.val-1, by
        rw [List.length_eraseIdx_of_lt i.isLt]
        have hj := j.isLt
        have hi := i.isLt
        split <;> omega⟩
    refine ⟨k, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    dsimp only [skipIndex, k]
    split <;> (try split) <;> omega
  · intro k _
    rfl

/-- Weighted double deletion is the actual single-deletion sum on the remaining list. -/
theorem sum_double_erasure [AddCommMonoid β] (l : List α) (i : Fin l.length)
    (F : α → List α → β) :
    (∑ j ∈ Finset.univ.erase i, F l[j.val] (remainingAt l i.val j.val)) =
      ∑ k : Fin (l.eraseIdx i.val).length,
        F (l.eraseIdx i.val)[k.val] ((l.eraseIdx i.val).eraseIdx k.val) := by
  rw [← sum_skipIndex l i (fun j => F l[j.val] (remainingAt l i.val j.val))]
  apply Finset.sum_congr rfl
  intro k _
  rw [surviving_value, double_erasure]

#print axioms skipIndex_ne
#print axioms surviving_value
#print axioms eraseIdx_comm_of_le
#print axioms double_erasure
#print axioms sum_skipIndex
#print axioms sum_double_erasure
end KWErasureReindexing

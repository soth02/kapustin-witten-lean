import GmOffDiagSym159
import GmOffDiagOverlap159
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Matrix
open GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
namespace GmDiagPaste255
theorem paste_diag255 {E : Type*} [TopologicalSpace E] (S : Set (ℝ × ℝ))
    (f g : ℝ × ℝ → E)
    (hf : ContinuousOn f (S ∩ {p : ℝ × ℝ | p.2 ≤ p.1}))
    (hg : ContinuousOn g (S ∩ {p : ℝ × ℝ | p.1 ≤ p.2}))
    (hfg : ∀ p ∈ S, p.2 = p.1 → f p = g p) :
    ContinuousOn (fun p : ℝ × ℝ => if p.2 ≤ p.1 then f p else g p) S := by
  apply ContinuousOn.if
  · intro p hp
    exact hfg p hp.1 (frontier_le_subset_eq continuous_snd continuous_fst hp.2)
  · simpa only [closure_le_eq continuous_snd continuous_fst] using hf
  · apply hg.mono
    intro p hp
    refine ⟨hp.1, ?_⟩
    have hc : p ∈ closure {q : ℝ × ℝ | q.1 < q.2} := by
      simpa only [not_le] using hp.2
    exact closure_lt_subset_le continuous_fst continuous_snd hc

theorem sixth_paste255
    (hPlus : ∀ (i : Fin 5) (n : Fin 3 → ℤ),
      ContinuousOn (fun p : ℝ × ℝ => mult i (kPlus n p.1 p.2) n p.1)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hMinus : ∀ (i : Fin 5) (n : Fin 3 → ℤ),
      ContinuousOn (fun p : ℝ × ℝ => mult i (kMinus n p.1 p.2) n p.1)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hEq : ∀ (i : Fin 5) (j : Fin 3) (y : ℝ), 0 < y →
      Nat.iterate (diff j) 6 (fun m : Fin 3 → ℤ => mult i (kPlus m y y) m y) =
        Nat.iterate (diff j) 6 (fun m : Fin 3 → ℤ => mult i (kMinus m y y) m y))
    (i : Fin 5) (j : Fin 3) (n : Fin 3 → ℤ) :
    ContinuousOn
      (fun p : ℝ × ℝ => Nat.iterate (diff j) 6
        (fun m : Fin 3 → ℤ =>
          mult i (if p.2 ≤ p.1 then kPlus m p.1 p.2 else kMinus m p.1 p.2) m p.1) n)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  let S := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  have itercont (a : (ℝ × ℝ) → (Fin 3 → ℤ) → M24)
      (ha : ∀ m, ContinuousOn (fun p => a p m) S) :
      ∀ k m, ContinuousOn (fun p => Nat.iterate (diff j) k (a p) m) S := by
    intro k
    induction k with
    | zero => exact ha
    | succ k ih =>
      intro m
      simpa only [Function.iterate_succ_apply', diff] using (ih (m + ej j)).sub (ih m)
  have hc := paste_diag255 S
    (fun p => Nat.iterate (diff j) 6 (fun m => mult i (kPlus m p.1 p.2) m p.1) n)
    (fun p => Nat.iterate (diff j) 6 (fun m => mult i (kMinus m p.1 p.2) m p.1) n)
    ((itercont _ (hPlus i) 6 n).mono Set.inter_subset_left)
    ((itercont _ (hMinus i) 6 n).mono Set.inter_subset_left)
    (by
      intro p hp he
      have hy : 0 < p.1 := hp.1
      simpa only [he] using congrFun (hEq i j p.1 hy) n)
  apply hc.congr
  intro p hp
  by_cases h : p.2 ≤ p.1 <;> simp only [h, ite_true, ite_false]

end GmDiagPaste255

import GmFourierContinuity249
import Mathlib.Topology.Instances.Matrix
open scoped BigOperators
open GmOffDiagOverlap159
set_option autoImplicit false
namespace GmLiftHR270
theorem hr_dom270 (j : Fin 3) (r : Fin 3 → ℝ) :
    (¬ ∃ k : ℤ, r j = 6 * (k : ℝ)) ↔ dj j r ≠ 0 :=
  (not_congr (GmFourierContinuity249.dj_eq_zero_iff249 j r)).symm
theorem hr_cont270 (G : (ℝ × ℝ) × (Fin 3 → ℝ) → Matrix (Fin 24) (Fin 24) ℂ)
    (hG : ContinuousOn G
      {q : (ℝ × ℝ) × (Fin 3 → ℝ) | ((∃ k : Fin 3, dj k q.2 ≠ 0) ∨ q.1.1 ≠ q.1.2) ∧
        0 < q.1.1 ∧ q.1.1 < 4 ∧ 0 < q.1.2 ∧ q.1.2 < 4})
    (HR : (Fin 3 → ℝ) → ℝ → ℝ → Matrix (Fin 24) (Fin 24) ℝ)
    (hHR : ∀ (r : Fin 3 → ℝ) (y s : ℝ), HR r y s = (G ((y, s), r)).map Complex.re) :
    ContinuousOn (fun x : (ℝ × ℝ) × (Fin 3 → ℝ) => HR x.2 x.1.1 x.1.2)
      {x : (ℝ × ℝ) × (Fin 3 → ℝ) | ((∃ j : Fin 3, ¬ ∃ k : ℤ, x.2 j = 6 * (k : ℝ)) ∨ x.1.1 ≠ x.1.2) ∧
        0 < x.1.1 ∧ x.1.1 < 4 ∧ 0 < x.1.2 ∧ x.1.2 < 4} := by
  have h1 : ContinuousOn (fun q : (ℝ × ℝ) × (Fin 3 → ℝ) => (G q).map Complex.re)
      {q : (ℝ × ℝ) × (Fin 3 → ℝ) | ((∃ k : Fin 3, dj k q.2 ≠ 0) ∨ q.1.1 ≠ q.1.2) ∧
        0 < q.1.1 ∧ q.1.1 < 4 ∧ 0 < q.1.2 ∧ q.1.2 < 4} :=
    (continuous_id.matrix_map Complex.continuous_re).comp_continuousOn hG
  refine (h1.mono ?_).congr ?_
  · rintro x ⟨hx, hy0, hy4, hs0, hs4⟩
    refine ⟨?_, hy0, hy4, hs0, hs4⟩
    rcases hx with ⟨j, hj⟩ | hne
    · exact Or.inl ⟨j, (hr_dom270 j x.2).mp hj⟩
    · exact Or.inr hne
  · intro x _
    show HR x.2 x.1.1 x.1.2 = (G x).map Complex.re
    rw [hHR]
theorem hr_per270 (G : (ℝ × ℝ) × (Fin 3 → ℝ) → Matrix (Fin 24) (Fin 24) ℂ)
    (hG : ∀ (p : ℝ × ℝ) (r : Fin 3 → ℝ) (k : Fin 3),
      G (p, r + (Pi.single k (6 : ℝ) : Fin 3 → ℝ)) = G (p, r) ∧
        G (p, r - (Pi.single k (6 : ℝ) : Fin 3 → ℝ)) = G (p, r))
    (HR : (Fin 3 → ℝ) → ℝ → ℝ → Matrix (Fin 24) (Fin 24) ℝ)
    (hHR : ∀ (r : Fin 3 → ℝ) (y s : ℝ), HR r y s = (G ((y, s), r)).map Complex.re) :
    ∀ (r : Fin 3 → ℝ) (y s : ℝ) (k : Fin 3),
      HR (r + (Pi.single k (6 : ℝ) : Fin 3 → ℝ)) y s = HR r y s ∧
        HR (r - (Pi.single k (6 : ℝ) : Fin 3 → ℝ)) y s = HR r y s := by
  intro r y s k
  exact ⟨by rw [hHR, hHR, (hG (y, s) r k).1], by rw [hHR, hHR, (hG (y, s) r k).2]⟩
end GmLiftHR270

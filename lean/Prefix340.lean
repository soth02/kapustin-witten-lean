import Consumer337
import CellSubspace329
import UnitNet

set_option autoImplicit false
noncomputable section
namespace HRKCover340
open MeasureTheory Set HRKFiniteRank314

/-- The reviewed children elaborate on the identical literal subspace. -/
theorem supplier_seam (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (ε : ℝ) (hε : 0 < ε) :
    (∀ f : Lp F 2 (mu R), f ∈ KWEnergyRestrict170.rkFamily R →
      ∃ g : Lp F 2 (mu R), g ∈ cellSpan R N ∧ ‖g‖ ≤ 1 ∧
        ‖f - g‖ ≤ Real.sqrt 3 * (2 * (2 * R + 2) / (N : ℝ))) ∧
    (∃ t : Set (Lp F 2 (mu R)), t.Finite ∧
      ∀ g : Lp F 2 (mu R), g ∈ cellSpan R N → ‖g‖ ≤ 1 →
        ∃ y ∈ t, ‖g - y‖ < ε / 2) := by
  letI := cellSpan_finiteDimensional R N
  exact ⟨fun f hf => HRKSameWitness337.rkB_approximation R hR N hN f hf,
    finite_dimensional_unit_net (cellSpan R N) (ε / 2) (by linarith)⟩

/-- Archimedean mesh choice; the tolerance and positive denominator are retained. -/
theorem mesh_choice (R : ℝ) (hR : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧
      Real.sqrt 3 * (2 * (2 * R + 2) / (N : ℝ)) < ε / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt 3 * (2 * (2 * R + 2)) / (ε / 2))
  refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), ?_⟩
  have hε2 : 0 < ε / 2 := by linarith
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hb : Real.sqrt 3 * (2 * (2 * R + 2)) / (ε / 2) <
      ((n + 1 : ℕ) : ℝ) := by
    exact hn.trans (by simp)
  have hh := (div_lt_iff₀ hε2).1 hb
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ hN).2
  nlinarith

end HRKCover340

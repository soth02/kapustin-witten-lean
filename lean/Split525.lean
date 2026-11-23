import Admission525
set_option autoImplicit false
noncomputable section
namespace KWS4S5
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff

/-- The stronger family conclusion retained from E1Bdd480, including CH regularity. -/
noncomputable def S4Family (L U v : ℕ → Point → ℝ) : Prop :=
  ∀ n, 2 ≤ n → CH 2 (v n) (eClosedBall (center n) (radius n)) ∧
    (∀ p ∈ eBall (center n) (radius n), residual (v n) p = 0) ∧
    (∀ p ∈ eClosedBall (center n) (radius n), L n p ≤ v n p ∧ v n p ≤ U n p)

theorem s4_family (hE : E1Bdd480) (lo hi : Point → ℝ)
    (L U : ℕ → Point → ℝ)
    (hpair : ∀ n, 2 ≤ n → KWJoin515.SmoothPair lo hi n (L n) (U n)) :
    ∃ v : ℕ → Point → ℝ, S4Family L U v := by
  classical
  have hex : ∀ n : ℕ, ∃ w : Point → ℝ, 2 ≤ n →
      CH 2 w (eClosedBall (center n) (radius n)) ∧
      (∀ p ∈ eBall (center n) (radius n), residual w p = 0) ∧
      (∀ p ∈ eClosedBall (center n) (radius n), L n p ≤ w p ∧ w p ≤ U n p) := by
    intro n
    by_cases hn : 2 ≤ n
    · obtain ⟨w, hw⟩ := s4_fixed hE lo hi (L n) (U n) n hn (hpair n hn)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨fun _ => 0, fun h => (hn h).elim⟩
  choose v hv using hex
  exact ⟨v, hv⟩

/-- The only unproved obligation in the S4/S5 split: uniform bounds for every
S4 family. This selects no solution and assumes no E1 bounded-domain theorem. -/
noncomputable def S5Uniform : Prop :=
  E2a480 → E2b480 → E2c480 →
  ∀ lo hi : Point → ℝ, BarrierHyp lo hi →
  ∀ L U : ℕ → Point → ℝ, (∀ n, 2 ≤ n → KWJoin515.SmoothPair lo hi n (L n) (U n)) →
  ∀ v : ℕ → Point → ℝ, S4Family L U v → KWLimit513.LocalC2Bounds v

theorem s4s5Uniform_of_S5 (h5 : S5Uniform) : KWJoin515.S4S5Uniform := by
  intro hE ha hb hc lo hi hbar L U hpair
  obtain ⟨v, hv⟩ := s4_family hE lo hi L U hpair
  exact ⟨v, h5 ha hb hc lo hi hbar L U hpair v hv, fun n hn => (hv n hn).2⟩
end KWS4S5

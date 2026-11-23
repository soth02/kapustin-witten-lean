import Join537
import Main709
set_option autoImplicit false
noncomputable section
namespace KWE1Bdd300
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff Topology

/-- Bounded Sattinger import. Only the two barrier-regularity premises of
Head511.E1Bdd480 change; the common open neighbourhood includes the sphere. -/
noncomputable def E1BddSmooth : Prop :=
  ∀ a : Point, ∀ r : ℝ, 0 < r → eClosedBall a r ⊆ scalarHalfSpace →
  ∀ lo hi g : Point → ℝ,
  (∃ V : Set Point, IsOpen V ∧ eClosedBall a r ⊆ V ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞) lo V ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞) hi V) →
  ContDiff ℝ (∞ : WithTop ℕ∞) g →
  (∀ p ∈ eClosedBall a r, lo p ≤ hi p) →
  (∀ p ∈ eBall a r, 0 ≤ residual lo p) →
  (∀ p ∈ eBall a r, residual hi p ≤ 0) →
  (∀ p ∈ eSphere a r, lo p ≤ g p ∧ g p ≤ hi p) →
  ∃ u : Point → ℝ, CH 2 u (eClosedBall a r) ∧
    (∀ p ∈ eBall a r, residual u p = 0) ∧
    (∀ p ∈ eSphere a r, u p = g p) ∧
    (∀ p ∈ eClosedBall a r, lo p ≤ u p ∧ u p ≤ hi p)

theorem global_pair_neighbourhood (lo hi : Point → ℝ)
    (hl : ContDiff ℝ (∞ : WithTop ℕ∞) lo)
    (hh : ContDiff ℝ (∞ : WithTop ℕ∞) hi) (a : Point) (r : ℝ) :
    ∃ V : Set Point, IsOpen V ∧ eClosedBall a r ⊆ V ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) lo V ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) hi V :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, hl.contDiffOn, hh.contDiffOn⟩

theorem s4_fixed (hE : E1BddSmooth) (lo hi L U : Point → ℝ)
    (n : ℕ) (hn : 2 ≤ n) (hpair : KWJoin515.SmoothPair lo hi n L U) :
    ∃ v : Point → ℝ, CH 2 v (eClosedBall (center n) (radius n)) ∧
      (∀ p ∈ eBall (center n) (radius n), residual v p = 0) ∧
      (∀ p ∈ eClosedBall (center n) (radius n), L p ≤ v p ∧ v p ≤ U p) := by
  obtain ⟨v, hv, heq, _, hs⟩ := hE (center n) (radius n) (radius_pos n hn)
    (closedBall_halfSpace n hn) L U L
    (global_pair_neighbourhood L U hpair.1 hpair.2.1 _ _) hpair.1
    (fun p hp => (hpair.2.2 p hp).1)
    (fun p hp => (hpair.2.2 p (KWS4S5.open_subset_closed _ _ hp)).2.1)
    (fun p hp => (hpair.2.2 p (KWS4S5.open_subset_closed _ _ hp)).2.2.1)
    (fun p hp => ⟨le_refl _, (hpair.2.2 p (le_of_eq hp)).1⟩)
  exact ⟨v, hv, heq, hs⟩
end KWE1Bdd300

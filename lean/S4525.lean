import Smoothing515
set_option autoImplicit false
noncomputable section
namespace KWS4S5
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff

theorem open_subset_closed (a : Point) (r : ℝ) : eBall a r ⊆ eClosedBall a r :=
  fun _ hp => show sqDist _ a ≤ r^2 from le_of_lt hp

theorem s4_of_admission (hE : E1Bdd480) (lo hi L U : Point → ℝ)
    (n : ℕ) (hn : 2 ≤ n) (hpair : KWJoin515.SmoothPair lo hi n L U)
    (hL : CH 2 L (eClosedBall (center n) (radius n)))
    (hU : CH 2 U (eClosedBall (center n) (radius n))) :
    ∃ v : Point → ℝ, CH 2 v (eClosedBall (center n) (radius n)) ∧
      (∀ p ∈ eBall (center n) (radius n), residual v p = 0) ∧
      (∀ p ∈ eClosedBall (center n) (radius n), L p ≤ v p ∧ v p ≤ U p) := by
  obtain ⟨v, hv, heq, _, hs⟩ := hE (center n) (radius n) (radius_pos n hn)
    (closedBall_halfSpace n hn) L U L hL hU hpair.1
    (fun p hp => (hpair.2.2 p hp).1)
    (fun p hp => (hpair.2.2 p (open_subset_closed _ _ hp)).2.1)
    (fun p hp => (hpair.2.2 p (open_subset_closed _ _ hp)).2.2.1)
    (fun p hp => ⟨le_refl _, (hpair.2.2 p (le_of_eq hp)).1⟩)
  exact ⟨v, hv, heq, hs⟩
end KWS4S5

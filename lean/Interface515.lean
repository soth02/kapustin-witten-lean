import Assemble511
import Sup512
import Corollaries513
set_option autoImplicit false
noncomputable section
namespace KWJoin515
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff Topology
noncomputable def SmoothPair (lo hi : Point → ℝ) (n : ℕ) (L U : Point → ℝ) : Prop :=
  ContDiff ℝ (∞ : WithTop ℕ∞) L ∧ ContDiff ℝ (∞ : WithTop ℕ∞) U ∧
  ∀ p ∈ eClosedBall (center n) (radius n),
    L p ≤ U p ∧ 0 ≤ residual L p ∧ residual U p ≤ 0 ∧
    |L p - lo p| ≤ 1 / (n : ℝ) ∧ |U p - hi p| ≤ 1 / (n : ℝ)
noncomputable def S4S5Uniform : Prop :=
  E1Bdd480 → E2a480 → E2b480 → E2c480 →
  ∀ lo hi : Point → ℝ, BarrierHyp lo hi →
  ∀ L U : ℕ → Point → ℝ, (∀ n, 2 ≤ n → SmoothPair lo hi n (L n) (U n)) →
  ∃ v : ℕ → Point → ℝ, KWLimit513.LocalC2Bounds v ∧
    ∀ n, 2 ≤ n →
      (∀ p ∈ eBall (center n) (radius n), residual (v n) p = 0) ∧
      (∀ p ∈ eClosedBall (center n) (radius n), L n p ≤ v n p ∧ v n p ≤ U n p)
end KWJoin515

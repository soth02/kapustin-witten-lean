import Leaves659
set_option autoImplicit false
noncomputable section
namespace KWHBar677
open KWCoordinateLaplacian KWTargetApproximation KWMinimumTarget KWRootL1eAdapter247 KWScalarEnd124
open Filter Set
open scoped Topology

def L3planar : Prop :=
∀ (d : Data) (M : ℝ), ScalarData d → 0 < d.a → 0 ≤ M →
    (∀ p ∈ KWTargetPerturbation.halfSpace,
      |U d p - Real.log (p 3 * distanceProduct d p)| ≤ M) →
    ∀ q : Point, q.2.2 = 0 → 4 * d.a < rad q.1 q.2.1 q.2.2 →
      ∀ᶠ p in nhds q, 0 < p.2.2 → 4 * d.a ≤ rad p.1 p.2.1 p.2.2 →
        d.scalar p - (u2 p.1 p.2.1 p.2.2 + (4 * d.a * (M + Real.log 4 + 1) / rad p.1 p.2.1 p.2.2
          - 3 * d.a ^ 2 / rad p.1 p.2.1 p.2.2 ^ 2)) < 0 ∧
        (u2 p.1 p.2.1 p.2.2 - (4 * d.a * (M + Real.log 4 + 1) / rad p.1 p.2.1 p.2.2
          - 3 * d.a ^ 2 / rad p.1 p.2.1 p.2.2 ^ 2)) - d.scalar p < 0

def L3sphere : Prop :=
∀ (d : Data) (M : ℝ), ScalarData d → 0 < d.a → 0 ≤ M →
    (∀ p ∈ KWTargetPerturbation.halfSpace,
      |U d p - Real.log (p 3 * distanceProduct d p)| ≤ M) →
    ∀ q : Point, rad q.1 q.2.1 q.2.2 = 4 * d.a →
      ∀ᶠ p in nhds q, 0 < p.2.2 → 4 * d.a ≤ rad p.1 p.2.1 p.2.2 →
        d.scalar p - (u2 p.1 p.2.1 p.2.2 + (4 * d.a * (M + Real.log 4 + 1) / rad p.1 p.2.1 p.2.2
          - 3 * d.a ^ 2 / rad p.1 p.2.1 p.2.2 ^ 2)) < 0 ∧
        (u2 p.1 p.2.1 p.2.2 - (4 * d.a * (M + Real.log 4 + 1) / rad p.1 p.2.1 p.2.2
          - 3 * d.a ^ 2 / rad p.1 p.2.1 p.2.2 ^ 2)) - d.scalar p < 0

theorem rad_continuous : Continuous (fun p : Point => rad p.1 p.2.1 p.2.2) := by
  unfold rad
  fun_prop

theorem L3_of_planar_sphere (hp : L3planar) (hs : L3sphere) : KWHBarRoute659.L3 := by
  intro d M hd ha hM hS2 q hq
  rcases lt_trichotomy (rad q.1 q.2.1 q.2.2) (4 * d.a) with hr | hr | hr
  · have hn : ∀ᶠ p in 𝓝 q, rad p.1 p.2.1 p.2.2 < 4 * d.a :=
      (rad_continuous.continuousAt.tendsto).eventually (eventually_lt_nhds hr)
    filter_upwards [hn] with p hp
    intro _ he
    exact (not_lt_of_ge he hp).elim
  · exact hs d M hd ha hM hS2 q hr
  · have hy : q.2.2 = 0 := hq.resolve_right (ne_of_gt hr)
    exact hp d M hd ha hM hS2 q hy hr

end KWHBar677

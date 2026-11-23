import Smoothing515
set_option autoImplicit false
noncomputable section
namespace KWJoin515
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511 Filter
open scoped ContDiff Topology

theorem smooth_family (ha : KWMollify512.C2Approximation)
    (lo hi : Point → ℝ) (hB : BarrierHyp lo hi) :
    ∃ L U : ℕ → Point → ℝ, ∀ n, 2 ≤ n → SmoothPair lo hi n (L n) (U n) := by
  classical
  have hh (n : ℕ) : ∃ L U, 2 ≤ n → SmoothPair lo hi n L U := by
    by_cases hn : 2 ≤ n
    · obtain ⟨L, U, h⟩ := smooth_pair ha lo hi hB n hn
      exact ⟨L,U,fun _ => h⟩
    · exact ⟨lo,hi,fun h => (hn h).elim⟩
  choose L U h using hh
  exact ⟨L,U,h⟩

theorem e1Lean_of_imports (h1 : E1Bdd480) (ha : E2a480) (hb : E2b480) (hc : E2c480)
    (hex : KWLimit513.C2Extraction) (happ : KWMollify512.C2Approximation)
    (hunif : S4S5Uniform) : E1Lean := by
  intro lo hi hcoeff hB
  obtain ⟨L,U,hLU⟩ := smooth_family happ lo hi hB
  obtain ⟨v,hv,hvn⟩ := hunif h1 ha hb hc lo hi hB L U hLU
  apply KWLimit513.solution_of_extraction hex v hv lo hi
  · intro p hp
    have he := compact_exhaustion {p} (isCompact_singleton) (Set.singleton_subset_iff.mpr hp)
    filter_upwards [he, eventually_ge_atTop 2] with n hn hn2
    exact (hvn n hn2).1 p (hn (Set.mem_singleton p))
  · intro p hp
    have he := compact_exhaustion {p} (isCompact_singleton) (Set.singleton_subset_iff.mpr hp)
    filter_upwards [he, eventually_ge_atTop 2] with n hn hn2
    have hpc : p ∈ eClosedBall (center n) (radius n) := by
      have hpo : sqDist p (center n) < (radius n)^2 := hn (Set.mem_singleton p)
      exact hpo.le
    have hs := (hLU n hn2).2.2 p hpc
    have ho := (hvn n hn2).2 p hpc
    have hL := abs_le.mp hs.2.2.2.1
    have hU := abs_le.mp hs.2.2.2.2
    constructor <;> linarith
end KWJoin515

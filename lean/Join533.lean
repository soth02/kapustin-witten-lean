import Join515
import Step2533
import Compose533
set_option autoImplicit false
noncomputable section
namespace KWS4S5R3
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511 KWRepair528
open scoped ContDiff Topology ENNReal

theorem laplaceHolderBootstrap_of_step3 (hcomp : Step3Composition) : LaplaceHolderBootstrap := by
  intro ha hb lo hi hbar L U hpair v hv a R hR hH
  obtain ⟨C, N, hC⟩ := uniform_chNorm_one ha hb lo hi hbar L U v hpair hv a R hR hH
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (compact_exhaustion _ (eClosedBall_compact a R hR.le) hH)
  obtain ⟨B, hB⟩ := hcomp a R hR hH (max C 0) (max C 0)
    (le_max_right C 0) (le_max_right C 0)
  refine ⟨B, max N (max M 2), ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ≤ n := le_trans (le_max_left M 2) (le_trans (le_max_right N _) hn)
  have hn2 : 2 ≤ n := le_trans (le_max_right M 2) (le_trans (le_max_right N _) hn)
  obtain ⟨hs, hh⟩ := chNorm_one_value_bounds (hC n hnN).2
  exact hB (v n) (classicalLap (v n))
    ((hC n hnN).1.1.continuousOn.mono (eBall_subset_closed a R))
    (fun p hp => hs p (eBall_subset_closed a R hp))
    (fun p hp q hq => hh p (eBall_subset_closed a R hp) q (eBall_subset_closed a R hq))
    (fun p hp => lap_eq_rhs hv hn2 (hM n hnM (eBall_subset_closed a R hp)))

theorem s4s5Uniform_of_step3 (hcomp : Step3Composition) : KWJoin515.S4S5Uniform :=
  s4s5Uniform_of_laplaceHolder (laplaceHolderBootstrap_of_step3 hcomp)
theorem e1Lean_of_step3 (hcomp : Step3Composition)
    (h1 : E1Bdd480) (ha : E2a480) (hb : E2b480) (hc : E2c480)
    (hex : KWLimit513.C2Extraction) (happ : KWMollify512.C2Approximation) : E1Lean :=
  KWJoin515.e1Lean_of_imports h1 ha hb hc hex happ (s4s5Uniform_of_step3 hcomp)
end KWS4S5R3

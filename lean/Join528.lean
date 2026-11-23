import Schauder528
import Modulus528
set_option autoImplicit false
noncomputable section
namespace KWRepair528
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff Topology ENNReal

theorem s5Uniform_of_laplaceHolder (hboot : LaplaceHolderBootstrap) : KWS4S5.S5Uniform := by
  intro ha hb hc lo hi hbar L U hpair v hv K hK hH
  obtain ⟨a, r, R, hr, hrR, hKr, hRH⟩ := compact_inside_nested_balls K hK hH
  obtain ⟨D, N, hD⟩ := local_chNorm_bound hboot ha hb hc lo hi hbar L U v hpair hv a r R hr hrR hRH
  obtain ⟨M, hM⟩ := s4_eventual_regular L U v hv K hK hH
  refine ⟨max N M, ?_, ?_, ?_⟩
  · intro n hn
    exact hM n (le_trans (le_max_right N M) hn)
  · intro j hj
    refine ⟨max D 0, ?_⟩
    intro n hn p hp
    exact norm_jet_le (hD n (le_trans (le_max_left N M) hn)) j hj p (hKr hp)
  · intro j hj eps heps
    obtain ⟨d, hd, hmod⟩ := chNorm_uniform_equicontinuity v (eClosedBall a r) D N hD j hj eps heps
    refine ⟨d, hd, ?_⟩
    intro n hn p hp q hq hpq
    exact hmod n (le_trans (le_max_left N M) hn) p (hKr hp) q (hKr hq) hpq

theorem s4s5Uniform_of_laplaceHolder (hboot : LaplaceHolderBootstrap) : KWJoin515.S4S5Uniform :=
  KWS4S5.s4s5Uniform_of_S5 (s5Uniform_of_laplaceHolder hboot)
end KWRepair528

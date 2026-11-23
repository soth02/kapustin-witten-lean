import Extraction520
set_option autoImplicit false
noncomputable section
namespace KWExtract526
open Filter Set KWCoordinateLaplacian KWMinimumTarget KWLimit513
open scoped Topology ContDiff

theorem localC2Bounds_comp (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v)
    (phi : ℕ → ℕ) (hphi : StrictMono phi) : LocalC2Bounds (v ∘ phi) := by
  intro K hK hKH
  obtain ⟨N, hr, hbnd, heq⟩ := hb K hK hKH
  refine ⟨N, ?_, ?_, ?_⟩
  · intro n hn
    exact hr (phi n) (hn.trans (hphi.id_le n))
  · intro j hj
    obtain ⟨C, hC⟩ := hbnd j hj
    exact ⟨C, fun n hn p hp => hC (phi n) (hn.trans (hphi.id_le n)) p hp⟩
  · intro j hj eps heps
    obtain ⟨delta, hd, hD⟩ := heq j hj eps heps
    exact ⟨delta, hd, fun n hn p hp q hq hpq => hD (phi n) (hn.trans (hphi.id_le n)) p hp q hq hpq⟩
end KWExtract526

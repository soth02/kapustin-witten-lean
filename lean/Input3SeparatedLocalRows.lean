import Input3SeparatedSourceRows
import Input3RemoteJumpSource
open Set Filter MeasureTheory KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3SeparatedSource

theorem local_rows {Γ : Set Point} {V G : Point→St} (hc : ContinuousOn G Slab)
    (hi : IntegrableOn G (Q0box 0)) (hm : modes V G) {d : ℝ} (hd : 0<d)
    (ht : ∀ p∈Γ, ∀ q∈Slab, dist q p<d → G q=0 ∧ q∈Q0box 0) : Input3MaskedJets.LocalRows V G Γ := by
  obtain ⟨e,H,he,hH,hs⟩ := Input3LocalGreen.source_separation hd ht
  obtain ⟨B,hB,hr⟩ := rows_small hc hi hm he hH hs
  have hj := Input3RemoteJump.source_small hc he hH hs
  refine ⟨e,B,he,hB,?_⟩
  intro p hp a ha
  filter_upwards [hr p hp a ha,hj p hp a ha] with T hR hJ
  exact fun q hq hqp haq h2 l => ⟨hR q hq hqp haq h2 l,hJ q hq hqp haq h2 l⟩

end Input3SeparatedSource

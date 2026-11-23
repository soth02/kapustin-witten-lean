import Input3MaskedSourceMass
import Input3RemoteSeparatedWindow
open Set Filter MeasureTheory KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open Input3AllPeriodSeparation (Space Label)
open GmOffDiagOverlap159 (dj)
open Input3PhysicalKernel (disp)
open Input3ContinuousWindow (box window)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3SeparatedSource

theorem rows_small {V G : Point→St} {Γ : Set Point}
    (hc : ContinuousOn G Slab) (hi : IntegrableOn G (Q0box 0)) (hm : modes V G)
    {e H : ℝ} (he : 0<e) (hH : 0<H)
    (hs : ∀ p∈Γ, ∀ q∈Slab, dist q p<e → ∀ z∈Q0box 0, G z≠0 →
      e≤|q 3-z 3| ∨ ∃ j : Fin 3, H≤‖dj j (disp q z)‖) :
    ∃ B : ℝ, 0≤B ∧ ∀ p∈Γ, ∀ a : ℝ, 0<a → ∀ᶠ T : ℕ in atTop,
      ∀ q∈Slab, dist q p<e → a≤q 3 → q 3≤2 → ∀ (l : Fin 24) (i : Fin 5),
      ‖Input3MaskedJets.row (box T) (fun n => (window T n:ℂ)) V l i q‖≤B*q 3 := by
  obtain ⟨K,hK,hW⟩ := Input3RemoteFloor.separated_window he hH
  refine ⟨K*packCost*sourceMass G,mul_nonneg (mul_nonneg hK.le packCost_nonneg) (sourceMass_nonneg G),?_⟩
  intro p hp a ha
  filter_upwards [hW a ha] with T hT
  intro q hq hqp haq h2 l i
  apply integrate_row _ _ hc hi hm hq (by linarith) i l hK.le
  intro z hz hn j
  exact hT i haq hq.2 hz.1.2.1 hz.1.2.2 (disp q z) (hs p hp q hq hqp z hz.1 hn) l j

end Input3SeparatedSource

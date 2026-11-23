import WeakActualField
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Bases

/-! Local representatives of one raw field agree pointwise on overlaps.
The global almost-everywhere statement is assembled only over a countable
subcover, never over the original possibly uncountable family. -/
noncomputable section
set_option autoImplicit false
namespace KWContinuousRepresentativePatch
open KWTargetPerturbation MeasureTheory Set Filter TopologicalSpace
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F]

theorem exists_continuousOn_representative (H : Set Point) (u : Point→F)
    (hlocal : ∀p∈H,∃W : Set Point,IsOpen W ∧ p∈W ∧ W⊆H ∧
      ∃v : Point→F,Continuous v ∧ u =ᵐ[volume.restrict W] v) :
    ∃v : Point→F,ContinuousOn v H ∧ u =ᵐ[volume.restrict H] v := by
  classical
  have hd : ∀p : H,∃W : Set Point,IsOpen W ∧ (p:Point)∈W ∧ W⊆H ∧
      ∃v : Point→F,Continuous v ∧ u =ᵐ[volume.restrict W] v := fun p=>hlocal p p.2
  choose W hWo hpW hWH v hv hae using hd
  let patched : Point→F := fun x=>if hx : x∈H then v ⟨x,hx⟩ x else 0
  have hcompat (p q : H) : EqOn (v p) (v q) (W p∩W q) := by
    have hp : u =ᵐ[volume.restrict (W p∩W q)] v p :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae p)
    have hq : u =ᵐ[volume.restrict (W p∩W q)] v q :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae q)
    exact Measure.eqOn_open_of_ae_eq (hp.symm.trans hq) ((hWo p).inter (hWo q))
      (hv p).continuousOn (hv q).continuousOn
  have heq (p : H) : EqOn patched (v p) (W p) := by
    intro x hx
    have hxH : x∈H := hWH p hx
    simp only [patched,dif_pos hxH]
    exact hcompat ⟨x,hxH⟩ p ⟨hpW ⟨x,hxH⟩,hx⟩
  have hcont : ContinuousOn patched H := by
    intro x hx
    let p : H := ⟨x,hx⟩
    have he : patched =ᶠ[𝓝 x] v p :=
      Filter.eventuallyEq_of_mem ((hWo p).mem_nhds (hpW p)) (heq p)
    exact ((hv p).continuousAt.congr_of_eventuallyEq he).continuousWithinAt
  have hcover : (⋃p : H,W p)=H := by
    apply subset_antisymm
    · exact iUnion_subset hWH
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,hpW ⟨x,hx⟩⟩
  obtain ⟨T,hT,hTU⟩ := isOpen_iUnion_countable W hWo
  have hcountableCover : (⋃p∈T,W p)=H := hTU.trans hcover
  refine ⟨patched,hcont,?_⟩
  rw [←hcountableCover]
  apply (ae_eq_restrict_biUnion_iff W hT u patched).mpr
  intro p _hpT
  filter_upwards [hae p,ae_restrict_mem (hWo p).measurableSet] with x hx hxW
  exact hx.trans (heq p hxW).symm

end KWContinuousRepresentativePatch

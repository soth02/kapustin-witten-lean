import ActualGlobalC1Representative
import A3LocalSmoothGluing

/-! Finite-order representatives assemble on the SAME fixed continuous field.
The universal finite-order premise is explicit: this module does not prove
the nonlinear bootstrap or the smoothing supplier. -/
noncomputable section
set_option autoImplicit false
namespace KWFiniteOrderRepresentativeAssembly
open KWTargetPerturbation KWTargetEnergy KWRegularityImports
open KWA3LocalSmoothGluing KWA3SmoothCoreTools MeasureTheory Set Filter
open scoped ContDiff Topology

theorem same_field_contDiffOn_of_local_order (raw v : Correction)
    (hv : ContinuousOn (correctionValue v) halfSpace)
    (hae : correctionValue raw =ᵐ[halfSpaceMeasure] correctionValue v)
    (n : ℕ)
    (hlocal : ∀ p ∈ halfSpace, ∃ U : Set Point,
      IsOpen U ∧ p ∈ U ∧ U ⊆ halfSpace ∧ ∃ w : Correction,
        ContDiffOn ℝ n (correctionValue w) U ∧
        correctionValue raw =ᵐ[volume.restrict U] correctionValue w) :
    ContDiffOn ℝ n (correctionValue v) halfSpace := by
  intro p hp
  obtain ⟨U,hU,hpU,hUH,w,hw,hwe⟩ := hlocal p hp
  have hr : correctionValue raw =ᵐ[volume.restrict U] correctionValue v :=
    ae_restrict_of_ae_restrict_of_subset hUH hae
  have heq : EqOn (correctionValue v) (correctionValue w) U :=
    Measure.eqOn_open_of_ae_eq (hr.symm.trans hwe) hU (hv.mono hUH) hw.continuousOn
  have hev : correctionValue v =ᶠ[𝓝 p] correctionValue w :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hpU) heq
  exact ((hw.contDiffAt (hU.mem_nhds hpU)).congr_of_eventuallyEq hev).contDiffWithinAt

/-- One quantifier over natural derivative order, with neighborhoods allowed
to depend on the order. A finite list of regularity cases is insufficient. -/
theorem same_field_smooth_of_all_finite_orders (raw v : Correction)
    (hv : ContinuousOn (correctionValue v) halfSpace)
    (hae : correctionValue raw =ᵐ[halfSpaceMeasure] correctionValue v)
    (hfinite : ∀ n : ℕ, ∀ p ∈ halfSpace, ∃ U : Set Point,
      IsOpen U ∧ p ∈ U ∧ U ⊆ halfSpace ∧ ∃ w : Correction,
        ContDiffOn ℝ n (correctionValue w) U ∧
        correctionValue raw =ᵐ[volume.restrict U] correctionValue w) :
    ContDiffOn ℝ ∞ (correctionValue v) halfSpace := by
  apply contDiffOn_infty.mpr
  intro n
  exact same_field_contDiffOn_of_local_order raw v hv hae n (hfinite n)

theorem local_smooth_of_all_finite_orders (raw v : Correction)
    (hv : ContinuousOn (correctionValue v) halfSpace)
    (hae : correctionValue raw =ᵐ[halfSpaceMeasure] correctionValue v)
    (hfinite : ∀ n : ℕ, ∀ p ∈ halfSpace, ∃ U : Set Point,
      IsOpen U ∧ p ∈ U ∧ U ⊆ halfSpace ∧ ∃ w : Correction,
        ContDiffOn ℝ n (correctionValue w) U ∧
        correctionValue raw =ᵐ[volume.restrict U] correctionValue w) :
    LocalSmoothRepresentatives raw := by
  have hs := same_field_smooth_of_all_finite_orders raw v hv hae hfinite
  intro p hp
  exact ⟨halfSpace,halfSpace_open,hp,Subset.rfl,v,hs,hae.symm⟩

end KWFiniteOrderRepresentativeAssembly

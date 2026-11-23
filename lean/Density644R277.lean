import Adapter644R277
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
set_option autoImplicit false
noncomputable section
namespace KWHx644
open MeasureTheory KWHx612 KWSzaHtail258 KWSeamm280 KWHx608
open scoped ContDiff ComplexInnerProductSpace Topology

theorem orthogonal_eq_zero (f : Carrier muX) (hf : f ∈ physicalDomainᗮ) : f = 0 := by
  have hopen : IsOpen {x : X3 | 0 < x 2} := isOpen_lt continuous_const (continuous_apply 2)
  letI : IsLocallyFiniteMeasure muX := by
    unfold muX
    exact Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  have hloc : LocallyIntegrable (f : X3 → CValue) muX :=
    (Lp.memLp f).locallyIntegrable (by norm_num)
  have hae := hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hloc.locallyIntegrableOn _) (fun g hg hgc hgs => ?_)
  · apply Lp.ext
    filter_upwards [hae, ae_restrict_mem hopen.measurableSet, Lp.coeFn_zero CValue 2 muX] with x hx hmem hz
    exact (hx hmem).trans hz.symm
  · apply integral_eq_zero_of_forall_integral_inner_eq_zero (𝕜 := ℂ)
      (fun x : X3 => g x • f x)
      (hloc.integrable_smul_left_of_hasCompactSupport hg.continuous hgc)
    intro c
    have ht : Test603 (fun x : X3 => g x • c) := by
      refine ⟨hg.smul contDiff_const, hgc.smul_right, ?_⟩
      exact (tsupport_smul_subset_left g (fun _ : X3 => c)).trans hgs
    have hp := ((Submodule.mem_orthogonal physicalDomain f).mp hf) (qLinear ⟨_, ht⟩) (LinearMap.mem_range_self qLinear ⟨_, ht⟩)
    rw [L2.inner_def] at hp
    convert hp using 1
    apply integral_congr_ae
    filter_upwards [q_rep (fun x : X3 => g x • c) ht] with x hx
    change @Inner.inner ℂ CValue _ c (g x • f x) = @Inner.inner ℂ CValue _ (q (fun x : X3 => g x • c) ht x) (f x)
    rw [hx]
    rw [inner_smul_right_eq_smul, inner_smul_left_eq_smul]

theorem physicalDomain_dense : Dense (physicalDomain : Set (Carrier muX)) := by
  have hb : physicalDomainᗮ = ⊥ := by
    apply le_antisymm
    · intro f hf
      simpa only [Submodule.mem_bot] using orthogonal_eq_zero f hf
    · exact bot_le
  have ht : physicalDomain.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hb]
    exact Submodule.bot_orthogonal_eq_top
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, ht]
  rfl

theorem T_d_dense (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d) :
    Dense ((T_d d hs).domain : Set (Carrier muX)) := physicalDomain_dense
end KWHx644

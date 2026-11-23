import Input3PhysicalIdentification
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

open KWTargetPerturbation MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace Input3PhysicalKernel

def sourceCell : Set Point := {q | (∀ j : Fin 3, -3 ≤ q j.castSucc ∧ q j.castSucc < 3) ∧
  0 < q 3 ∧ q 3 < 4}

noncomputable def sourceMeasure : Measure Point :=
  (volume.restrict sourceCell).withDensity (fun q => ENNReal.ofReal (q 3)⁻¹)

noncomputable def psi (i : Fin 5) (h : Point → KWFmu370.St) (p q : Point) : KWFmu370.St :=
  physical i p q (h q - h p)

theorem guardSection_measurable (p : Point) : MeasurableSet {q | Guard p q} := by
  by_cases hp : p ∈ KWMW272.Slab
  · have slab : MeasurableSet KWMW272.Slab := by
      exact (measurableSet_Ioo.preimage (measurable_pi_apply (3 : Fin 4)) :
        MeasurableSet ((fun q : Point => q 3) ⁻¹' Ioo (0 : ℝ) 4))
    have lattice (j : Fin 3) : MeasurableSet {q : Point | ∃ k : ℤ,
        p j.castSucc - q j.castSucc = 6 * (k : ℝ)} := by
      simp only [setOf_exists]
      exact MeasurableSet.iUnion fun k =>
        measurableSet_eq_fun (measurable_const.sub (measurable_pi_apply _)) measurable_const
    have horizontal : MeasurableSet {q : Point | ∃ j : Fin 3, ¬ ∃ k : ℤ,
        p j.castSucc - q j.castSucc = 6 * (k : ℝ)} := by
      simp only [setOf_exists]
      exact MeasurableSet.iUnion fun j => (lattice j).compl
    have vertical : MeasurableSet {q : Point | p 3 ≠ q 3} :=
      (measurableSet_eq_fun measurable_const (measurable_pi_apply _)).compl
    simpa only [Guard, hp, true_and, guard_iff] using slab.inter (horizontal.union vertical)
  · simp [Guard,hp]

theorem psi_continuousOn (i : Fin 5) (h : Point → KWFmu370.St)
    (hh : ContinuousOn h KWMW272.Slab) (p : Point) :
    ContinuousOn (psi i h p) {q | Guard p q} := by
  have hK : ContinuousOn (physical i p) {q | Guard p q} :=
    (continuousOn i).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => hq)
  exact hK.clm_apply ((hh.mono (fun _ hq => hq.2.1)).sub continuousOn_const)

/-- The zero completion makes the actual subtracted action measurable even when h was only
assumed continuous on the open slab. The measure may in particular be the 920 source measure. -/
theorem psi_measurable (i : Fin 5) (h : Point → KWFmu370.St)
    (hh : ContinuousOn h KWMW272.Slab) (p : Point) : Measurable (psi i h p) := by
  classical
  let S := {q : Point | Guard p q}
  have hm := (psi_continuousOn i h hh p).measurable_piecewise
    (continuousOn_const (c := (0 : KWFmu370.St))) (guardSection_measurable p)
  have he : S.piecewise (psi i h p) (fun _ => 0) = psi i h p := by
    funext q
    by_cases hq : Guard p q
    · simp [Set.piecewise, S, hq]
    · simp [Set.piecewise, S, hq, psi, offGuard _ _ _ hq]
  rw [← he]
  exact hm

theorem psi_aesm (i : Fin 5) (h : Point → KWFmu370.St)
    (hh : ContinuousOn h KWMW272.Slab) (p : Point) :
    AEStronglyMeasurable (psi i h p) sourceMeasure :=
  (psi_measurable i h hh p).aestronglyMeasurable

/-- Absolute integrability with the source weight on compact subsets of the guarded fibre.
The compact set may meet the equal-height slice. -/
theorem psi_local_weighted (i : Fin 5) (h : Point → KWFmu370.St)
    (hh : ContinuousOn h KWMW272.Slab) (p : Point) {K : Set Point} (hK : IsCompact K)
    (hguard : K ⊆ {q | Guard p q}) :
    IntegrableOn (fun q : Point => (q 3)⁻¹ • psi i h p q) K volume := by
  have hv : ContinuousOn (fun q : Point => (q 3)⁻¹) K :=
    (continuous_apply (3 : Fin 4)).continuousOn.inv₀ (fun q hq =>
      ne_of_gt (show 0 < q 3 from (hguard hq).2.1.1))
  exact (hv.smul ((psi_continuousOn i h hh p).mono hguard)).integrableOn_compact hK

/-- On compact guarded subsets of the literal half-open fundamental cell, the
subtracted action is Bochner integrable against the original unnormalized dz ds/s. -/
theorem psi_local_source (i : Fin 5) (h : Point → KWFmu370.St)
    (hh : ContinuousOn h KWMW272.Slab) (p : Point) {K : Set Point} (hK : IsCompact K)
    (hguard : K ⊆ {q | Guard p q}) (hcell : K ⊆ sourceCell) :
    IntegrableOn (psi i h p) K sourceMeasure := by
  unfold IntegrableOn sourceMeasure
  rw [restrict_withDensity hK.measurableSet, Measure.restrict_restrict_of_subset hcell]
  apply (integrable_withDensity_iff_integrable_smul' (f := fun q : Point => ENNReal.ofReal (q 3)⁻¹)
    (ENNReal.measurable_ofReal.comp (measurable_pi_apply (3 : Fin 4)).inv)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).2
  apply (psi_local_weighted i h hh p hK hguard).congr
  filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt (show 0 < q 3 from (hguard hq).2.1.1)))]

end Input3PhysicalKernel

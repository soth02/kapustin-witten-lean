import AnalyticShapes713
import KerRealStep5A5Completion754
import KerRealDyadicTrace776
import KerRealTraceEnergy776

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWRegularityImports KWCSliceJets KWSequential713
open KerRealStep5A5Completion754 KerRealTraceEnergy776 KerRealDyadicTrace776
open scoped ContDiff ENNReal Topology

-- KerReal step-5 row A3.BottomTrace (census kerreal-census-773-86f8b8, PRINTS.txt:40-47).
-- Target: the closed Prop below with NO binders; its pp.fullNames print must equal the census literal of KWSequential713.BottomTrace.
namespace KerRealStep5RowA3BottomTrace776

theorem value_norm_sq (v : SliceCorrection) (z : SpatialPoint) :
    ‖value v z‖^2 = ∑ i : Slot, (sliceCoefficient v z i)^2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Slot => ℝ) (value v z)

theorem value_slice_continuous (v : SliceCorrection)
    (hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun q : Horizontal => value v ![q 0,q 1,y]) := by
  have hcurve : Continuous (fun q : Horizontal => (![q 0,q 1,y] : SpatialPoint)) := by
    apply continuous_pi
    intro j
    fin_cases j
    · change Continuous (fun q : Horizontal => q 0)
      exact continuous_apply 0
    · change Continuous (fun q : Horizontal => q 1)
      exact continuous_apply 1
    · change Continuous (fun _ : Horizontal => y)
      exact continuous_const
  apply (PiLp.continuous_equiv_symm 2 _).comp
  apply continuous_pi
  intro i
  exact (coefficient_smooth v hv i).continuousOn.comp_continuous hcurve
    (fun q => by simpa [spatialH] using hy)

theorem bottomTrace : KWSequential713.BottomTrace := by
  intro v hv he K hK
  obtain ⟨hfib, hint⟩ := fibre_energy v he
  let E : Horizontal → ℝ := fun q => ∫ t, spatialDensity v ![q 0,q 1,t] ∂rayMeasure
  have hbound : ∀ y : ℝ, 0 < y →
      (fun q : Horizontal => ‖value v ![q 0,q 1,y]‖^2) ≤ᵐ[volume]
        (fun q => 144*y*E q) := by
    intro y hy
    filter_upwards [hfib] with q hq
    have hslot (i : Slot) : (sliceCoefficient v ![q 0,q 1,y] i)^2 ≤ 6*y*E q := by
      apply scalar_trace_bound (fibre_smooth v hv i q) hq
      · intro t ht
        rw [fibre_deriv]
        simpa using slot_energy_le v ![q 0,q 1,t] i 2
      · exact hy
    rw [value_norm_sq]
    calc
      _ ≤ ∑ _i : Slot, 6*y*E q := Finset.sum_le_sum (fun i _ => hslot i)
      _ = 144*y*E q := by simp [Slot, Fintype.card_prod]; ring
  have hupper : ∀ y : ℝ, 0 < y →
      (∫ q in K, ‖value v ![q 0,q 1,y]‖^2) ≤ 144*y*(∫ q in K, E q) := by
    intro y hy
    calc
      _ ≤ ∫ q in K, 144*y*E q := by
        apply integral_mono_ae
          (((value_slice_continuous v hv hy).norm.pow 2).continuousOn.integrableOn_compact hK)
          (hint.integrableOn.const_mul (144*y))
        exact ae_restrict_of_ae (hbound y hy)
      _ = _ := integral_const_mul _ _
  have hlim : Tendsto (fun y : ℝ => 144*y*(∫ q in K, E q))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun y : ℝ => 144*y*(∫ q in K, E q)) := by fun_prop
    simpa using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun y => integral_nonneg (fun _ => sq_nonneg _))
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact hupper y hy

end KerRealStep5RowA3BottomTrace776

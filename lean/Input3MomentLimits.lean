import Input3ProjectedMoment

open KWTargetPerturbation KWXprimeU1
open Input3PhysicalKernel (pt pt_height pt_slab)
open KWFmu370 (St)
open Input3FiniteChart (Space)
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3OriginalProjectors

theorem moment_tendsto (n : Label) (x : Space) (U : Point → St) (L : Filter ℝ) [L.IsCountablyGenerated]
    (hb : ∀ᶠ s in L, s ∈ band) (hc : ContinuousOn U KWMW272.Slab)
    {B : ℝ} (hB : ∀ p ∈ Q, ‖U p‖ ≤ B) (v : Space → St)
    (hv : ∀ z ∈ cell, Tendsto (fun s => U (pt z s)) L (𝓝 (v z))) :
    Tendsto (moment n x U) L (𝓝 ((1/216:ℝ) • ∫ z in cell, weight n x z • v z)) := by
  let μ := volume.restrict cell
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ,cell] using Input3SmoothPeriodicTests.finite_cube⟩
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun s z => weight n x z • U (pt z s)) (f := fun z => weight n x z • v z) (fun _ => 2*B)
    (hb.mono (fun s hs => (slice_int n x U hc hs).aestronglyMeasurable)) (hb.mono (fun s hs => ?_))
    (integrable_const _) ?_
  · exact h.const_smul (1/216:ℝ)
  · filter_upwards [ae_restrict_mem (CubeOrthogonality1160.measurableSet_Q 3)] with z hz
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (weight_le n x z) (hB _ (Input3FiniteChart.chart_pt hs hz)) (norm_nonneg _) (by norm_num)
  · filter_upwards [ae_restrict_mem (CubeOrthogonality1160.measurableSet_Q 3)] with z hz
    exact (hv z hz).const_smul (weight n x z)

theorem moment_cont (n : Label) (x : Space) (U : Point → St) (hc : ContinuousOn U KWMW272.Slab)
    {B : ℝ} (hB : ∀ p ∈ Q, ‖U p‖ ≤ B) : ContinuousOn (moment n x U) band := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  apply moment_tendsto n x U (𝓝 s) (isOpen_Ioo.mem_nhds hs) hc hB (fun z => U (pt z s))
  intro z _
  have hpt : Continuous (pt z) := Input3SourceBand.continuous_pt.comp (continuous_id.prodMk continuous_const)
  exact (hc.continuousAt (KWMW272.Slab_open.mem_nhds ((pt_slab z s).2 hs))).comp
    (f := pt z) hpt.continuousAt

theorem moment_trace (n : Label) (x : Space) (U : Point → St) (hc : ContinuousOn U KWMW272.Slab)
    {B : ℝ} (hB : ∀ p ∈ Q, ‖U p‖ ≤ B) (hT : TraceBC U) :
    Tendsto (fun s => KWXprimeU0.PiPlus (moment n x U s)) (𝓝[<] 4) (𝓝 0) := by
  let P := KWXprimeU0.PiPlus.toContinuousLinearMap
  let Z := fun p => P (U p)
  have he (s : ℝ) (hs : s ∈ band) : P (moment n x U s) = moment n x Z s := by
    rw [moment,map_smul,← P.integral_comp_comm (slice_int n x U hc hs)]
    simp only [moment,Z,map_smul]
  have hl : Tendsto (moment n x Z) (𝓝[<] 4) (𝓝 ((1/216:ℝ) • ∫ z in cell, weight n x z • (0:St))) := by
    apply moment_tendsto n x Z _ (Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<4)) (P.continuous.comp_continuousOn hc)
      (B := ‖P‖*B) (fun p hp => (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB p hp) (norm_nonneg _)))
    intro z _
    have ht := hT z
    rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0:ℝ)<4)] at ht
    have eqpt (s : ℝ) : pt z s = atHeight z s := by
      funext i
      refine Fin.lastCases ((pt_height z s).trans (atHeight_y z s).symm) (fun j => ?_) i
      simp [pt,Fin.snoc_castSucc,atHeight_tangential]
    simpa only [Z,P,eqpt,LinearMap.coe_toContinuousLinearMap'] using ht
  simp only [smul_zero,integral_zero] at hl
  apply hl.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<4)] with s hs using (he s hs).symm

end Input3OriginalProjectors

import Input3AllPeriodChartSeparation
import Input3MomentDerivative
import Input3TangentIntegration

open Set Filter MeasureTheory KWTargetPerturbation KWFmu370 KWMW268 KWGraph545
open CubeOrthogonality1160
open Input3PhysicalKernel (pt pt_slab)
open Input3OriginalProjectors (band slice_cont)
open Input3SourceModes (coord)
open Input3ModeCommutation (slot slot_cont)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodSeparation

/-- Vertical differentiation at the actual C¹ regularity of the corrected state,
for every period and every interior height. Compactness is used only on an
interior height neighborhood times the closure of the literal horizontal cell. -/
theorem height_extraction (k : ℕ) (U : Point → St) (hU : ContDiffOn ℝ 1 U KWMW272.Slab)
    {s : ℝ} (hs : s ∈ band) (l : Fin 24) (n : Label) :
    HasDerivAt (fun t => chartCoefficient k U t l n) (chartCoefficient k (slot U 3) s l n) s := by
  let A := a k
  let δ := min s (4-s)/2
  have hδ : 0<δ := half_pos (lt_min hs.1 (sub_pos.mpr hs.2))
  have near {t : ℝ} (ht : t ∈ Icc (s-δ) (s+δ)) : t ∈ band := by
    have ha := min_le_left s (4-s)
    have hb := min_le_right s (4-s)
    dsimp [δ] at ht
    have h0 := hs.1
    have h4 := hs.2
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let box := univ.pi (fun _ : Fin 3 => Icc (-A) A)
  let K := Icc (s-δ) (s+δ) ×ˢ box
  have hc : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hK : IsCompact K := isCompact_Icc.prod hc
  let F (t : ℝ) (x : Space) := phase A n x * coord l (U (pt x t))
  let G (t : ℝ) (x : Space) := phase A n x * coord l (slot U 3 (pt x t))
  have cG : ContinuousOn (fun p : ℝ × Space => G p.1 p.2) K := by
    exact ((continuous_phase A n).comp continuous_snd).continuousOn.mul
      ((coord l).continuous.comp_continuousOn ((slot_cont U hU 3).comp
        Input3SourceBand.continuous_pt.continuousOn (fun p h => (pt_slab ..).2 (near h.1))))
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn cG
  have inband {t : ℝ} (ht : t ∈ Metric.ball s δ) : t ∈ Icc (s-δ) (s+δ) := by
    rw [Real.ball_eq_Ioo] at ht
    exact ⟨ht.1.le,ht.2.le⟩
  let μ := volume.restrict (Q A)
  haveI : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (Q_subset A)) hc.measure_lt_top⟩
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball s δ, ‖G t x‖ ≤ M := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Q A)] with x hx
    exact fun t ht => hM (t,x) ⟨inband ht,Q_subset A hx⟩
  have cF {t : ℝ} (ht : t ∈ band) : Continuous (F t) :=
    (continuous_phase A n).mul ((coord l).continuous.comp (slice_cont U hU.continuousOn ht))
  have cGs : Continuous (G s) :=
    (continuous_phase A n).mul ((coord l).continuous.comp (slice_cont _ (slot_cont U hU 3) hs))
  have hder (x : Space) {t : ℝ} (ht : t ∈ band) : HasDerivAt (fun y => F y x) (G t x) t := by
    have hp := (pt_slab x t).2 ht
    have du := (hU.differentiableOn le_rfl _ hp).differentiableAt (KWMW272.Slab_open.mem_nhds hp)
    exact (((coord l).hasFDerivAt.comp_hasDerivAt t
      (du.hasFDerivAt.comp_hasDerivAt t (Input3OriginalProjectors.pt_deriv x t))).const_mul (phase A n x))
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := G)
    (x₀ := s) (bound := fun _ => M) hδ
    (by filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
        exact (cF (near (inband ht))).aestronglyMeasurable)
    (integrableOn_Q_of_continuous A (cF hs)) cGs.aestronglyMeasurable hbound (integrable_const M)
    (Eventually.of_forall fun x t ht => hder x (near (inband ht)))
  exact d.2.const_mul ((((2*A)^3 : ℝ)⁻¹ : ℝ):ℂ)

end Input3AllPeriodSeparation

import Input3ProjectorAssembly
import Input3ProjectionSamples
import Input3SourceBand
import MWLitSpModeLiftRhoBoundLean790

open KWTargetPerturbation KWXprimeU1
open Input3PhysicalKernel (pt pt_height pt_slab)
open KWFmu370 (St)
open Input3FiniteChart (Space)
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3OriginalProjectors

abbrev cell := CubeOrthogonality1160.Q 3
abbrev band := Ioo (0:ℝ) 4

noncomputable def weight (n : Label) (x z : Space) : ℝ :=
  MWLitSpModeContract784.modeKernel n (x-z)

theorem weight_cont (n : Label) (x : Space) : Continuous (weight n x) :=
  (MWLitPairedProjectionOrthogonality910.continuous_modeKernel _).comp
    (continuous_const.sub continuous_id)

theorem weight_le (n : Label) (x z : Space) : |weight n x z| ≤ 2 :=
  MWLitPairedProjectionOrthogonality910.abs_modeKernel_le_two _ _

noncomputable def moment (n : Label) (x : Space) (U : Point → St) (s : ℝ) : St :=
  (1/216:ℝ) • ∫ z in cell, weight n x z • U (pt z s)

def ProfileBound (C : ℝ) (f : ℝ → St) : Prop :=
  (∀ s ∈ band, ‖f s‖ ≤ C) ∧ ∀ s ∈ band, ∀ t ∈ band, |s-t| ≤ s/2 →
    ‖f s - f t‖ ≤ C * (|s-t|/s)^(1/3:ℝ)

theorem slice_cont (U : Point → St) (hU : ContinuousOn U KWMW272.Slab)
    {s : ℝ} (hs : s ∈ band) : Continuous (fun z : Space => U (pt z s)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hp : Continuous (fun z : Space => pt z s) :=
    Input3SourceBand.continuous_pt.comp (continuous_const.prodMk continuous_id)
  exact (hU.continuousAt (KWMW272.Slab_open.mem_nhds ((pt_slab z s).2 hs))).comp (f := fun r : Space => pt r s) hp.continuousAt

theorem slice_int (n : Label) (x : Space) (U : Point → St) (hU : ContinuousOn U KWMW272.Slab)
    {s : ℝ} (hs : s ∈ band) :
    IntegrableOn (fun z => weight n x z • U (pt z s)) cell :=
  CubeOrthogonality1160.integrableOn_Q_of_continuous _ ((weight_cont n x).smul (slice_cont U hU hs))

theorem dist_same (z : Space) (s t : ℝ) : dist (pt z s) (pt z t) = |s-t| := by
  have he : pt z s - pt z t = Pi.single (3:Fin 4) (s-t) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change pt z s 3 - pt z t 3 = (Pi.single (3:Fin 4) (s-t) : Point) 3
      rw [pt_height,pt_height,Pi.single_eq_same]
    · simp [pt,Fin.snoc_castSucc,Pi.single_eq_of_ne (show j.castSucc ≠ (3:Fin 4) from Fin.castSucc_ne_last j)]
  rw [dist_eq_norm,he,Pi.norm_single,Real.norm_eq_abs]

theorem cell_mass : volume.real cell = 216 := by
  rw [cell,CubeOrthogonality1160.Q_eq]
  simp [Measure.real,volume_pi_pi,Real.volume_Ioo,Fin.prod_univ_three]
  norm_num

theorem moment_bound (n : Label) (x : Space) (U : Point → St) (hU : ContinuousOn U KWMW272.Slab)
    {C : ℝ} (_hC : 0 ≤ C) (hR : KWFprime255.RhoBound C U) :
    ProfileBound (2*C) (moment n x U) := by
  have hnorm {f : Space → St} {D : ℝ} (h : ∀ z ∈ cell, ‖f z‖ ≤ D) :
      ‖(1/216:ℝ) • ∫ z in cell, f z‖ ≤ D := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have e := norm_setIntegral_le_of_norm_le_const Input3SmoothPeriodicTests.finite_cube h
    rw [cell_mass] at e
    linarith
  constructor
  · intro s hs
    apply hnorm
    intro z hz
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (weight_le n x z) (hR.1 _ (Input3FiniteChart.chart_pt hs hz))
      (norm_nonneg _) (by norm_num)
  · intro s hs t ht hst
    unfold moment
    rw [← smul_sub,← integral_sub (slice_int n x U hU hs) (slice_int n x U hU ht)]
    apply hnorm
    intro z hz
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    have hd : dist (pt z s) (pt z t) ≤ pt z s 3 / 2 := by rwa [dist_same,pt_height]
    have e := hR.2 (pt z s) (Input3FiniteChart.chart_pt hs hz) (pt z t) (Input3FiniteChart.chart_pt ht hz) hd
    rw [dist_same,pt_height] at e
    exact (mul_le_mul (weight_le n x z) e (norm_nonneg _) (by norm_num)).trans_eq (by ring)

end Input3OriginalProjectors

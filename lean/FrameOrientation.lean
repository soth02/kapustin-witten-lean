import BentSmoothness
import BentSupport
import BoundaryConclusions
import Mathlib.Topology.Compactness.Compact

/-! Uniform positive Jacobians and nondegenerate ordered Gram--Schmidt
frames for the actual small-bend maps. Positivity is obtained at zero
amplitude and propagated uniformly over the actual compact support window.
No frame nondegeneracy or orientation hypothesis is supplied. -/
set_option maxHeartbeats 800000

noncomputable section
namespace KWTargetFrameOrientation
open KWTargetApproximation KWTargetBentSmoothness KWTargetBentSupport
open Set Filter
open scoped Topology ContDiff

def jacobian (d : Data) (s : Amplitude) (q : BoundaryPoint) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => column d s q j i

def FrameConditions (d : Data) (s : Amplitude) (q : BoundaryPoint) : Prop :=
  0 < (jacobian d s q).det ∧
  0 < euclideanNorm (column d s q 0) ∧
  0 < euclideanNorm (secondRemainder d s q) ∧
  0 < euclideanNorm (thirdRemainder d s q) ∧
  0 < (frameMatrix3 d s q).det

private theorem dot_continuous : Continuous (fun z : BoundaryPoint × BoundaryPoint => dot z.1 z.2) := by
  unfold dot
  fun_prop

private theorem norm_continuous : Continuous (euclideanNorm : BoundaryPoint → ℝ) := by
  unfold euclideanNorm
  exact Real.continuous_sqrt.comp (dot_continuous.comp (continuous_id.prodMk continuous_id))

private theorem normalize_continuousAt (v : BoundaryPoint) (hv : 0 < euclideanNorm v) :
    ContinuousAt normalize v := by
  exact (norm_continuous.continuousAt.inv₀ (ne_of_gt hv)).smul continuousAt_id

theorem column_continuous (d : Data) (hd : ValidData d) (i : Fin 3) :
    Continuous (fun z : Amplitude × BoundaryPoint => column d z.1 z.2 i) := by
  have ht : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : (Amplitude × BoundaryPoint) × BoundaryPoint => psi d z.1.1 z.2) :=
    (joint_psi_smooth d hd).comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (Continuous.fderiv ht continuous_snd (by norm_num)).clm_apply continuous_const

private theorem geometry_zero (d : Data) (q : BoundaryPoint) : FrameConditions d 0 q := by
  have hz := (ValidGeometry_zero d).2.2.2.2.2.2 q
  exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,by rw [frameMatrix3_zero]; norm_num⟩

private theorem dot_along {v w : Amplitude × BoundaryPoint → BoundaryPoint}
    {z : Amplitude × BoundaryPoint} (hv : ContinuousAt v z) (hw : ContinuousAt w z) :
    ContinuousAt (fun x => dot (v x) (w x)) z :=
  dot_continuous.continuousAt.comp (f := fun x => (v x,w x)) (hv.prodMk hw)

private theorem norm_along {v : Amplitude × BoundaryPoint → BoundaryPoint}
    {z : Amplitude × BoundaryPoint} (hv : ContinuousAt v z) :
    ContinuousAt (fun x => euclideanNorm (v x)) z :=
  norm_continuous.continuousAt.comp (f := v) hv

private theorem normalize_along {v : Amplitude × BoundaryPoint → BoundaryPoint}
    {z : Amplitude × BoundaryPoint} (hv : ContinuousAt v z) (hn : 0 < euclideanNorm (v z)) :
    ContinuousAt (fun x => normalize (v x)) z := by
  unfold KWTargetApproximation.normalize
  exact ((norm_along hv).inv₀ (ne_of_gt hn)).smul hv

private theorem frame_continuousAt_zero (d : Data) (hd : ValidData d) (q : BoundaryPoint) :
    (∀ i, ContinuousAt (fun z : Amplitude × BoundaryPoint => frame d z.1 z.2 i) (0,q)) ∧
    ContinuousAt (fun z : Amplitude × BoundaryPoint => secondRemainder d z.1 z.2) (0,q) ∧
    ContinuousAt (fun z : Amplitude × BoundaryPoint => thirdRemainder d z.1 z.2) (0,q) := by
  have hz := geometry_zero d q
  have hc (i : Fin 3) := (column_continuous d hd i).continuousAt (x := (0,q))
  have hfirst : ContinuousAt (fun z : Amplitude × BoundaryPoint => firstFrame d z.1 z.2) (0,q) := by
    unfold firstFrame
    exact normalize_along (hc 0) hz.2.1
  have hsecond : ContinuousAt (fun z : Amplitude × BoundaryPoint => secondRemainder d z.1 z.2) (0,q) := by
    unfold secondRemainder
    exact (hc 1).sub ((dot_along hfirst (hc 1)).smul hfirst)
  have hsecondFrame : ContinuousAt (fun z : Amplitude × BoundaryPoint => secondFrame d z.1 z.2) (0,q) := by
    unfold secondFrame
    exact normalize_along hsecond hz.2.2.1
  have hthird : ContinuousAt (fun z : Amplitude × BoundaryPoint => thirdRemainder d z.1 z.2) (0,q) := by
    unfold thirdRemainder
    exact ((hc 2).sub ((dot_along hfirst (hc 2)).smul hfirst)).sub
      ((dot_along hsecondFrame (hc 2)).smul hsecondFrame)
  refine ⟨?_,hsecond,hthird⟩
  intro i
  fin_cases i
  · exact hfirst
  · exact hsecondFrame
  · change ContinuousAt (fun z : Amplitude × BoundaryPoint => normalize (thirdRemainder d z.1 z.2)) (0,q)
    exact normalize_along hthird hz.2.2.2.1

private theorem conditions_eventually_at_zero (d : Data) (hd : ValidData d) (q : BoundaryPoint) :
    ∀ᶠ z : Amplitude × BoundaryPoint in 𝓝 (0,q), FrameConditions d z.1 z.2 := by
  have hz := geometry_zero d q
  have hf := frame_continuousAt_zero d hd q
  have hJ : Continuous (fun z : Amplitude × BoundaryPoint => jacobian d z.1 z.2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply i).comp (column_continuous d hd j)
  have hQ : ContinuousAt (fun z : Amplitude × BoundaryPoint => frameMatrix3 d z.1 z.2) (0,q) := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (continuous_apply i).continuousAt.comp (hf.1 j)
  have hdetQ : ContinuousAt (fun z : Amplitude × BoundaryPoint => (frameMatrix3 d z.1 z.2).det) (0,q) :=
    continuous_id.matrix_det.continuousAt.comp (f := fun z : Amplitude × BoundaryPoint => frameMatrix3 d z.1 z.2) hQ
  have he0 := (hJ.matrix_det.continuousAt (x := (0,q))).tendsto.eventually (eventually_gt_nhds hz.1)
  have he1 := (norm_along ((column_continuous d hd 0).continuousAt (x := (0,q)))).tendsto.eventually (eventually_gt_nhds hz.2.1)
  have he2 := (norm_along hf.2.1).tendsto.eventually (eventually_gt_nhds hz.2.2.1)
  have he3 := (norm_along hf.2.2).tendsto.eventually (eventually_gt_nhds hz.2.2.2.1)
  have he4 := hdetQ.tendsto.eventually (eventually_gt_nhds hz.2.2.2.2)
  filter_upwards [he0,he1,he2,he3,he4] with z h0 h1 h2 h3 h4
  exact ⟨h0,h1,h2,h3,h4⟩

private theorem columns_outside (d : Data) (hd : ValidData d) (s : Amplitude)
    (q : BoundaryPoint) (hq : q ∉ window d) (i : Fin 3) :
    column d s q i=column d 0 q i := by
  have he : psi d s =ᶠ[𝓝 q] psi d 0 := by
    filter_upwards [(window_compact d hd).isClosed.isOpen_compl.mem_nhds hq] with x hx
    have hh := displacement_zero_outside d hd s x hx
    simpa [psi_zero,sub_eq_zero] using hh
  unfold column
  rw [he.fderiv_eq]

private theorem conditions_outside (d : Data) (hd : ValidData d) (s : Amplitude)
    (q : BoundaryPoint) (hq : q ∉ window d) : FrameConditions d s q := by
  have hc := columns_outside d hd s q hq
  have hz := geometry_zero d q
  have hJ : jacobian d s q = jacobian d 0 q := by
    ext i j
    exact congrFun (hc j) i
  have hQ : frameMatrix3 d s q = frameMatrix3 d 0 q := by
    ext i j
    fin_cases j <;> simp [frameMatrix3, frame, firstFrame, secondFrame,
      secondRemainder, thirdRemainder, hc]
  unfold FrameConditions at hz ⊢
  rw [hJ, hQ]
  simpa only [firstFrame,secondFrame,secondRemainder,thirdRemainder,hc] using hz

/-- One radius in amplitude space ensures positive orientation and all three
Gram--Schmidt denominators, at every point of the whole boundary space. -/
theorem small_frame_geometry (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, ‖s‖ < rho →
      ∀ q : BoundaryPoint, FrameConditions d s q := by
  have he : ∀ᶠ s : Amplitude in 𝓝 0, ∀ q ∈ window d, FrameConditions d s q := by
    apply (window_compact d hd).eventually_forall_of_forall_eventually
    intro q _
    exact conditions_eventually_at_zero d hd q
  obtain ⟨rho,hrho,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨rho,hrho,?_⟩
  intro s hs q
  by_cases hq : q ∈ window d
  · exact hball (by simpa only [Metric.mem_ball,dist_zero_right] using hs) q hq
  · exact conditions_outside d hd s q hq

end KWTargetFrameOrientation


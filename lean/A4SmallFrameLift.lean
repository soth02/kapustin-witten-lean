import A4FrameExtraction
import JointApproximation
import SmallBendGeometry
import BentSupport

/-! A global near-identity chart for the actual Gram--Schmidt frame.
The radius comes from the literal compactly supported bend geometry. -/
noncomputable section
namespace KWA4SmallFrameLift
open KWTargetApproximation KWMinimumTarget KWTargetBentSupport
open KWA4Fixtures KWA4Quaternion KWSU2Coordinates
open Set Filter
open scoped Topology ContDiff
local instance : NormedAddCommGroup (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.normedSpace
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

private theorem outside_matrix (d:Data) (hd:ValidData d) (s:Amplitude)
    (q:BoundaryPoint) (hq:q∉window d) : frameMatrix3 d s q=1 := by
  have he : psi d s =ᶠ[𝓝 q] psi d 0 := by
    filter_upwards [(window_compact d hd).isClosed.isOpen_compl.mem_nhds hq] with x hx
    simpa [psi_zero,sub_eq_zero] using displacement_zero_outside d hd s x hx
  have hc (i:Fin 3) : column d s q i=column d 0 q i := by
    unfold column
    rw [he.fderiv_eq]
  rw [←frameMatrix3_zero d q]
  ext i j
  fin_cases j <;> simp [frameMatrix3,frame,firstFrame,secondFrame,
    secondRemainder,thirdRemainder,hc]

/-- One amplitude radius gives a fixed positive trace gap on the entire
boundary space, not merely on a preselected compact ordinary region. -/
theorem uniform_trace_gap (d:Data) (hd:ValidData d) :
    ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho →
      ∀q:BoundaryPoint,2≤1+(frameMatrix3 d s q).trace := by
  have he : ∀ᶠs:Amplitude in 𝓝 0,∀q∈window d,2<1+(frameMatrix3 d s q).trace := by
    apply (window_compact d hd).eventually_forall_of_forall_eventually
    intro q _
    have hc : ContinuousAt (fun z:Amplitude×BoundaryPoint=>1+(frameMatrix3 d z.1 z.2).trace) (0,q) := by
      apply continuousAt_const.add
      unfold Matrix.trace
      simp only [Fin.sum_univ_three]
      have hi (i:Fin 3) : ContinuousAt (fun z:Amplitude×BoundaryPoint=>frameMatrix3 d z.1 z.2 i i) (0,q) :=
        (continuous_apply i).continuousAt.comp
          (KWTargetJointApproximation.frame_joint_smooth_at d hd 0 q (ValidGeometry_zero d) i).continuousAt
      exact ((hi 0).add (hi 1)).add (hi 2)
    have hz : (2:ℝ)<1+(frameMatrix3 d 0 q).trace := by rw [frameMatrix3_zero]; norm_num
    exact hc.tendsto.eventually (eventually_gt_nhds hz)
  obtain ⟨rho,hrho,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨rho,hrho,?_⟩
  intro s hs q
  by_cases hq:q∈window d
  · exact (hball (by simpa only [Metric.mem_ball,dist_zero_right] using
      (show ‖s‖≤amplitudeSize s from by
        apply (pi_norm_le_iff_of_nonneg (by unfold amplitudeSize; positivity)).mpr
        intro i
        fin_cases i <;> simp only [Real.norm_eq_abs,amplitudeSize]
        · exact le_add_of_nonneg_right (abs_nonneg _)
        · exact le_add_of_nonneg_left (abs_nonneg _)).trans_lt hs) q hq).le
  · rw [outside_matrix d hd s q hq]
    norm_num

def frameLift (d:Data) (s:Amplitude) (q:BoundaryPoint) : Mat :=
  spin (scalarPart (frameMatrix3 d s q)) (vectorPart (frameMatrix3 d s q))

private theorem lift_smooth (Q:BoundaryPoint→Matrix (Fin 3) (Fin 3) ℝ)
    (hQ:ContDiff ℝ (∞:WithTop ℕ∞) Q) (ht:∀q,0<1+(Q q).trace) :
    ContDiff ℝ (∞:WithTop ℕ∞) (fun q=>spin (scalarPart (Q q)) (vectorPart (Q q))) := by
  have htrace : ContDiff ℝ (∞:WithTop ℕ∞) (fun q=>1+(Q q).trace) := by
    apply contDiff_const.add
    unfold Matrix.trace
    apply ContDiff.sum
    intro i _
    exact contDiff_pi.mp (contDiff_pi.mp hQ i) i
  have ha : ContDiff ℝ (∞:WithTop ℕ∞) (fun q=>scalarPart (Q q)) :=
    (htrace.sqrt (fun q=>(ht q).ne')).div_const 2
  have hapos (q:BoundaryPoint) : 0<scalarPart (Q q) := by
    exact div_pos (Real.sqrt_pos.2 (ht q)) (by norm_num)
  have hv : ContDiff ℝ (∞:WithTop ℕ∞) (fun q=>vectorPart (Q q)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> apply ContDiff.div
    all_goals try exact (contDiff_pi.mp (contDiff_pi.mp hQ _) _).sub (contDiff_pi.mp (contDiff_pi.mp hQ _) _)
    all_goals try exact contDiff_const.mul ha
    all_goals intro q; exact mul_ne_zero (by norm_num) (hapos q).ne'
  have hac : ContDiff ℝ (∞:WithTop ℕ∞) (fun q=>(scalarPart (Q q):ℂ)) := Complex.ofRealCLM.contDiff.comp ha
  have hvc (i:Fin 3) : ContDiff ℝ (∞:WithTop ℕ∞) (fun q=>(vectorPart (Q q) i:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp hv i)
  have hm : ContDiff ℝ (∞:WithTop ℕ∞) (fun q=>matrix (vectorPart (Q q))) := by
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro j
    fin_cases i <;> fin_cases j
    · exact (contDiff_const.mul (hvc 0)).div_const 2
    · exact ((hvc 1).neg.add (contDiff_const.mul (hvc 2))).div_const 2
    · exact ((hvc 1).add (contDiff_const.mul (hvc 2))).div_const 2
    · exact (contDiff_const.mul (hvc 0)).div_const 2
  have h1 : ContDiff ℝ (∞:WithTop ℕ∞) (fun q => (scalarPart (Q q):ℂ) • (1:Mat)) := by
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro j
    exact hac.mul contDiff_const
  have h2 : ContDiff ℝ (∞:WithTop ℕ∞) (fun q => (2:ℝ) • matrix (vectorPart (Q q))) := contDiff_const.smul hm
  exact h1.add h2

/-- The literal frame has a globally smooth explicitSU2 lift and its
adjoint reproduces that frame. No supplied lift or central holonomy premise. -/
theorem small_frame_lift (d:Data) (hd:ValidData d) :
    ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho →
      ContDiff ℝ (∞:WithTop ℕ∞) (frameLift d s) ∧
      ∀q:BoundaryPoint,
        (frameLift d s q).conjTranspose*frameLift d s q=1 ∧
        (frameLift d s q).det=1 ∧
        ∀w:Vec,frameLift d s q*matrix w*(frameLift d s q).conjTranspose=
          matrix ((frameMatrix3 d s q).mulVec w) := by
  obtain ⟨r,hr,hgap⟩ := uniform_trace_gap d hd
  obtain ⟨rg,hrg,hgeom⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨min r rg,lt_min hr hrg,?_⟩
  intro s hs
  have hg := hgeom s (hs.trans_le (min_le_right _ _))
  have ht (q:BoundaryPoint) : 0<1+(frameMatrix3 d s q).trace :=
    lt_of_lt_of_le (by norm_num) (hgap s (hs.trans_le (min_le_left _ _)) q)
  refine ⟨lift_smooth _ hg.2.1 ht,?_⟩
  intro q
  exact KWA4FrameExtraction.extracted_SU2 _ (hg.2.2 q).1 (hg.2.2 q).2 (ht q)

end KWA4SmallFrameLift

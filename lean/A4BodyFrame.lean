import A4BodyCurve
import A4SmallFrameLift

noncomputable section
set_option maxHeartbeats 0
namespace KWA4BodyFrame
open KWTargetApproximation KWMinimumTarget KWSU2Coordinates KWA4Quaternion KWA4Fixtures
open KWA4FrameExtraction KWA4BodyAlgebra KWA4BodyCurve KWA4SmallFrameLift
open scoped ContDiff
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

/-- Public smoothness of the actual scalar/vector extraction coordinates.
Only positivity of the explicit trace chart is needed. -/
theorem extraction_smooth (Q : BoundaryPoint → Rot)
    (hQ : ContDiff ℝ (∞ : WithTop ℕ∞) Q) (ht : ∀ q, 0<1+(Q q).trace) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => scalarPart (Q q)) ∧
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => vectorPart (Q q)) := by
  have htrace : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => 1+(Q q).trace) := by
    apply contDiff_const.add
    unfold Matrix.trace
    apply ContDiff.sum
    intro i _
    exact contDiff_pi.mp (contDiff_pi.mp hQ i) i
  have ha : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => scalarPart (Q q)) :=
    (htrace.sqrt (fun q => (ht q).ne')).div_const 2
  refine ⟨ha,?_⟩
  have hapos (q : BoundaryPoint) : 0<scalarPart (Q q) :=
    div_pos (Real.sqrt_pos.2 (ht q)) (by norm_num)
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> apply ContDiff.div
  all_goals try exact (contDiff_pi.mp (contDiff_pi.mp hQ _) _).sub (contDiff_pi.mp (contDiff_pi.mp hQ _) _)
  all_goals try exact contDiff_const.mul ha
  all_goals intro q; exact mul_ne_zero (by norm_num) (hapos q).ne'

/-- One radius supplies the actual frame and lift, their smooth extraction
coordinates, and pointwise unit/reconstruction identities. No supplied lift,
body rate, differentiated action, or rotation hypothesis remains. -/
theorem small_frame_coordinates (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0<rho ∧ ∀ s : Amplitude, amplitudeSize s<rho →
      ContDiff ℝ (∞ : WithTop ℕ∞) (frameMatrix3 d s) ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => scalarPart (frameMatrix3 d s q)) ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => vectorPart (frameMatrix3 d s q)) ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) (frameLift d s) ∧
      ∀ q : BoundaryPoint,
        (scalarPart (frameMatrix3 d s q))^2+
          KWA4Quaternion.dot (vectorPart (frameMatrix3 d s q)) (vectorPart (frameMatrix3 d s q))=1 ∧
        actionMatrix (scalarPart (frameMatrix3 d s q)) (vectorPart (frameMatrix3 d s q)) =
          frameMatrix3 d s q := by
  obtain ⟨r,hr,hgap⟩ := uniform_trace_gap d hd
  obtain ⟨rg,hrg,hgeom⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨rl,hrl,hlift⟩ := small_frame_lift d hd
  refine ⟨min r (min rg rl),lt_min hr (lt_min hrg hrl),?_⟩
  intro s hs
  have hgs := hgeom s (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hls := hlift s (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have ht (q : BoundaryPoint) : 0<1+(frameMatrix3 d s q).trace :=
    lt_of_lt_of_le (by norm_num) (hgap s (hs.trans_le (min_le_left _ _)) q)
  have hc := extraction_smooth (frameMatrix3 d s) hgs.2.1 ht
  refine ⟨hgs.2.1,hc.1,hc.2,hls.1,?_⟩
  intro q
  have hq := hgs.2.2 q
  exact ⟨(extracted_unit _ hq.1 hq.2 (ht q)).2,
    extracted_actionMatrix _ hq.1 hq.2 (ht q)⟩

/-- The actual extracted frame lift has the prescribed body derivative in
every boundary direction. The factor one half compensates exactly for the
doubled-skew convention of axial. Only valid data and a sufficiently small
bend are hypotheses of the final supplier. -/
theorem small_frame_body (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0<rho ∧ ∀ s : Amplitude, amplitudeSize s<rho →
      ∀ q xi : BoundaryPoint,
        (frameLift d s q).conjTranspose * (fderiv ℝ (frameLift d s) q xi) =
          matrix ((1/2 : ℝ) • axial ((frameMatrix3 d s q).transpose *
            fderiv ℝ (frameMatrix3 d s) q xi)) := by
  obtain ⟨r,hr,hcoords⟩ := small_frame_coordinates d hd
  refine ⟨r,hr,?_⟩
  intro s hs q xi
  obtain ⟨hQ,ha,hv,hk,hpoint⟩ := hcoords s hs
  let gamma : ℝ → BoundaryPoint := fun t => q+t • xi
  have hline : HasDerivAt gamma xi 0 := by
    simpa only [gamma,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const xi).const_add q
  have hzero : gamma 0=q := by simp [gamma]
  have hca := (ha.differentiable (by simp) (gamma 0)).hasFDerivAt.comp_hasDerivAt 0 hline
  have hcv := (hv.differentiable (by simp) (gamma 0)).hasFDerivAt.comp_hasDerivAt 0 hline
  have hcQ := (hQ.differentiable (by simp) (gamma 0)).hasFDerivAt.comp_hasDerivAt 0 hline
  have hck := (hk.differentiable (by simp) (gamma 0)).hasFDerivAt.comp_hasDerivAt 0 hline
  have he := curve_body_axial (fun t => scalarPart (frameMatrix3 d s (gamma t)))
    (fun t => vectorPart (frameMatrix3 d s (gamma t)))
    (fun t => frameMatrix3 d s (gamma t)) _ _ 0 hca hcv
    (fun t => (hpoint (gamma t)).1) (fun t => (hpoint (gamma t)).2)
  change (frameLift d s (gamma 0)).conjTranspose * deriv (fun t => frameLift d s (gamma t)) 0 = _ at he
  have hkder := hck.deriv
  have hQder := hcQ.deriv
  simp only [Function.comp_def] at hkder hQder
  rw [hkder,hQder,hzero] at he
  simpa only [hzero] using he

/-- Vector form of the actual body-rate identity, with the derivative slots
computed from the extraction functions rather than supplied independently. -/
theorem small_frame_bodyRate (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0<rho ∧ ∀ s : Amplitude, amplitudeSize s<rho →
      ∀ q xi : BoundaryPoint,
        KWA4QuaternionCurve.bodyRate
          (scalarPart (frameMatrix3 d s q)) (vectorPart (frameMatrix3 d s q))
          (fderiv ℝ (fun x => scalarPart (frameMatrix3 d s x)) q xi)
          (fderiv ℝ (fun x => vectorPart (frameMatrix3 d s x)) q xi) =
        (1/2 : ℝ) • axial ((frameMatrix3 d s q).transpose *
          fderiv ℝ (frameMatrix3 d s) q xi) := by
  obtain ⟨r,hr,hcoords⟩ := small_frame_coordinates d hd
  refine ⟨r,hr,?_⟩
  intro s hs q xi
  obtain ⟨hQ,ha,hv,hk,hpoint⟩ := hcoords s hs
  let gamma : ℝ → BoundaryPoint := fun t => q+t • xi
  have hline : HasDerivAt gamma xi 0 := by
    simpa only [gamma,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const xi).const_add q
  have hzero : gamma 0=q := by simp [gamma]
  have hca := (ha.differentiable (by simp) (gamma 0)).hasFDerivAt.comp_hasDerivAt 0 hline
  have hcv := (hv.differentiable (by simp) (gamma 0)).hasFDerivAt.comp_hasDerivAt 0 hline
  have hcQ := (hQ.differentiable (by simp) (gamma 0)).hasFDerivAt.comp_hasDerivAt 0 hline
  have hunit (t : ℝ) := (hpoint (gamma t)).1
  have hbody := KWA4QuaternionCurve.actual_body_derivative
    (fun t => scalarPart (frameMatrix3 d s (gamma t)))
    (fun t => vectorPart (frameMatrix3 d s (gamma t))) 0 _ _ hca hcv hunit
  have he := curve_body_axial (fun t => scalarPart (frameMatrix3 d s (gamma t)))
    (fun t => vectorPart (frameMatrix3 d s (gamma t)))
    (fun t => frameMatrix3 d s (gamma t)) _ _ 0 hca hcv
    hunit (fun t => (hpoint (gamma t)).2)
  rw [hbody] at he
  have hQder := hcQ.deriv
  simp only [Function.comp_def] at hQder
  rw [hQder] at he
  have hvect := matrix_injective he
  simpa only [hzero] using hvect

end KWA4BodyFrame

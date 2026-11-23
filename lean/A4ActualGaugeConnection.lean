import A4ActualGauge

noncomputable section
set_option maxHeartbeats 0
namespace KWA4ActualGauge
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWSU2Coordinates KWA4Quaternion KWA4QuaternionCurve KWA4PhaseGauge KWA4PhaseJet
open KWA4Fixtures KWA4FrameExtraction KWA4BodyFrame KWA4BodyWithin KWA4PhaseCurve
open KWA4BoundaryPhase KWA4OrdinaryConnection KWA4LoopGauge Set
open scoped ContDiff
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

/-- The literal prescribed connection satisfies the differentiated gauge law.
All intermediate scalar/vector derivatives are actual derivatives of the
extraction and of the normalized polynomial phase. -/
theorem gauge_connection (d : Data) (s : Amplitude)
    (ha : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => scalarPart (frameMatrix3 d s q)))
    (hv : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => vectorPart (frameMatrix3 d s q)))
    (hu : ∀ q, (scalarPart (frameMatrix3 d s q))^2+
      KWA4Quaternion.dot (vectorPart (frameMatrix3 d s q)) (vectorPart (frameMatrix3 d s q))=1)
    (hbody : ∀ q xi,
      bodyRate (scalarPart (frameMatrix3 d s q)) (vectorPart (frameMatrix3 d s q))
        (fderiv ℝ (fun x => scalarPart (frameMatrix3 d s x)) q xi)
        (fderiv ℝ (fun x => vectorPart (frameMatrix3 d s x)) q xi) = contractedOmega d s q xi)
    (gamma : OrdinaryLoop d) (j : ℕ) (hj : j < gamma.count)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    loopConnection d s gamma j t =
      actualGauge d s (gamma.segment j t)*loopConnection d 0 gamma j t*
        (actualGauge d s (gamma.segment j t)).conjTranspose -
      derivWithin (fun u => actualGauge d s (gamma.segment j u)) (Icc (0:ℝ) 1) t*
        (actualGauge d s (gamma.segment j t)).conjTranspose := by
  let q := gamma.segment j t
  let vel := derivWithin (gamma.segment j) (Icc (0:ℝ) 1) t
  let a : ℝ → ℝ := fun u => scalarPart (frameMatrix3 d s (gamma.segment j u))
  let v : ℝ → Vec := fun u => vectorPart (frameMatrix3 d s (gamma.segment j u))
  let c : ℝ → ℝ := fun u => phaseC d (gamma.segment j u)
  let z : ℝ → ℝ := fun u => phaseS d (gamma.segment j u)
  let da := fderiv ℝ (fun x => scalarPart (frameMatrix3 d s x)) q vel
  let dv := fderiv ℝ (fun x => vectorPart (frameMatrix3 d s x)) q vel
  let rate := localPhaseRate d gamma j t
  have hp := ((gamma.regular j hj).differentiableOn le_rfl t ht).hasDerivWithinAt
  have had : HasDerivWithinAt a da (Icc 0 1) t :=
    (ha.differentiable (by simp) q).hasFDerivAt.comp_hasDerivWithinAt t hp
  have hvd : HasDerivWithinAt v dv (Icc 0 1) t :=
    (hv.differentiable (by simp) q).hasFDerivAt.comp_hasDerivWithinAt t hp
  have hphase := loop_phase_derivatives d gamma j hj t ht
  have hrot := rotation_hasDerivWithinAt c z v rate dv (Icc 0 1) t hphase.1 hphase.2 hvd
  have hk := spin_hasDerivWithinAt a (fun u => -rotation (c u) (z u) (v u))
    (Icc 0 1) t da _ had hrot.neg
  have hkd := hk.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  have htan := unit_tangent_within a v (Icc 0 1) t da dv had hvd ht
    (uniqueDiffOn_Icc_zero_one t ht) (fun u _ => hu (gamma.segment j u))
  have hjet := phase_free_gauge_jet (c t) (z t) (a t) da rate (v t) dv
    (phase_unit d q (gamma.avoids j hj t ht)) (hu q) htan
  have hb : bodyRate (a t) (v t) da dv=contractedOmega d s q vel := hbody q vel
  dsimp only at hjet
  rw [hb] at hjet
  change derivWithin (fun u => actualGauge d s (gamma.segment j u)) (Icc 0 1) t = _ at hkd
  rw [hkd,loopConnection_rotation,loopConnection_static]
  exact hjet.symm

/-- The actual boundary gauge and its differentiated law are supplied from
valid data and one small-bend radius. No gauge-law, lift, phase branch,
monodromy, scalar PDE or boundary asymptotic is assumed. -/
theorem small_actual_boundary_gauge (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0<rho ∧ ∀ s : Amplitude, amplitudeSize s<rho →
      BoundaryGauge d s (actualGauge d s) := by
  obtain ⟨rc,hrc,hcoords⟩ := small_frame_coordinates d hd
  obtain ⟨rb,hrb,hbody⟩ := small_frame_bodyRate d hd
  obtain ⟨ro,hro,homega⟩ := KWA4OrdinaryOmega.small_ordinary_omega d hd
  refine ⟨min rc (min rb ro),lt_min hrc (lt_min hrb hro),?_⟩
  intro s hs
  obtain ⟨_,ha,hv,_,hu⟩ := hcoords s (hs.trans_le (min_le_left _ _))
  have hb := hbody s (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have ho := homega s (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨gauge_regular d s ha hv,?_,?_,?_⟩
  · intro q hq
    exact (gauge_unit d s q hq (hu q).1).1
  · intro q hq
    exact (gauge_unit d s q hq (hu q).1).2
  · exact gauge_connection d s ha hv (fun q => (hu q).1)
      (fun q xi => (hb q xi).trans (ho q xi))

/-- Every ordinary loop has the prescribed central endpoint for the actual
bent connection. The loop is fixed before any boundary limit is considered. -/
theorem small_actual_prescribed_monodromy (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0<rho ∧ ∀ s : Amplitude, amplitudeSize s<rho →
      ∀ gamma : OrdinaryLoop d, PrescribedMonodromy d s gamma := by
  obtain ⟨rho,hrho,hg⟩ := small_actual_boundary_gauge d hd
  exact ⟨rho,hrho,fun s hs gamma =>
    prescribed_monodromy_of_boundary_gauge d s (actualGauge d s) (hg s hs) gamma⟩

end KWA4ActualGauge

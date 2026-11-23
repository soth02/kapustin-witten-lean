import CAngularShellLift

/-! # Seventh batch, consumer: the lifts respect subtraction and transport norm convergence

`liftGenLp` (hence `liftVLp`, `liftDLp`) is compatible with subtraction on actual `Lp` elements
(this is exactly where representative independence is used), its norm is `√c · ‖φ‖`, and
therefore `φₙ → φ` in `Lp ℝ 2 σplus` gives `liftVLp φₙ → liftVLp φ` and `liftDLp φₙ → liftDLp φ`
in `Lp ℝ 2 spatialMeasure`.  This is the "derived continuity sufficient for norm convergence"
of plan 007; no continuous-linear-map packaging (`→L[ℝ]`) is built here. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularShellLift

open MeasureTheory Measure Set Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWCorePolarSupport
open KWCReview008Completion KWAngularCarrier KWAngularShellNorm
open scoped ENNReal Classical

variable {g : ℝ → ℝ} {η : ℝ → ℝ}

/-- The `L²` lift respects subtraction (uses representative independence). -/
theorem liftGenLp_sub (hg : Measurable g) (hfin : cVE g < ∞) (φ ψ : Lp ℝ 2 σplus) :
    liftGenLp hg hfin (φ - ψ) = liftGenLp hg hfin φ - liftGenLp hg hfin ψ := by
  apply Lp.ext
  have hχ : (rep (φ - ψ) - (rep φ - rep ψ)) =ᵐ[σplus] 0 := by
    filter_upwards [rep_ae_eq (φ - ψ), rep_ae_eq φ, rep_ae_eq ψ, Lp.coeFn_sub φ ψ]
      with ω h1 h2 h3 h4
    simp only [Pi.sub_apply, Pi.zero_apply] at h4 ⊢
    linarith
  have hχm : Measurable (rep (φ - ψ) - (rep φ - rep ψ)) :=
    (rep_measurable _).sub ((rep_measurable _).sub (rep_measurable _))
  have h0 := liftGen_ae_eq_zero hg hχm hχ
  unfold liftGenLp
  filter_upwards [MemLp.coeFn_toLp (memLp_liftGen hg hfin (φ - ψ)),
    Lp.coeFn_sub ((memLp_liftGen hg hfin φ).toLp _) ((memLp_liftGen hg hfin ψ).toLp _),
    MemLp.coeFn_toLp (memLp_liftGen hg hfin φ), MemLp.coeFn_toLp (memLp_liftGen hg hfin ψ), h0]
    with z e1 e2 e3 e4 hz
  rw [e1, e2, Pi.sub_apply, e3, e4]
  have hz' : liftGen g (rep (φ - ψ) - (rep φ - rep ψ)) z = 0 := hz
  rw [liftGen_sub, liftGen_sub] at hz'
  linarith

theorem norm_liftGenLp (hg : Measurable g) (hfin : cVE g < ∞) (φ : Lp ℝ 2 σplus) :
    ‖liftGenLp hg hfin φ‖ = Real.sqrt (cVE g).toReal * ‖φ‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (liftGenLp hg hfin φ)), norm_sq_liftGenLp hg hfin φ,
    Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq (norm_nonneg φ)]

/-- **Consumer.**  Norm convergence of angular profiles transports to norm convergence of the
generic lifts. -/
theorem tendsto_liftGenLp (hg : Measurable g) (hfin : cVE g < ∞) {φ : ℕ → Lp ℝ 2 σplus}
    {φlim : Lp ℝ 2 σplus} (h : Tendsto φ atTop (𝓝 φlim)) :
    Tendsto (fun n => liftGenLp hg hfin (φ n)) atTop (𝓝 (liftGenLp hg hfin φlim)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  have key : ∀ n, ‖liftGenLp hg hfin (φ n) - liftGenLp hg hfin φlim‖
      = Real.sqrt (cVE g).toReal * ‖φ n - φlim‖ := fun n => by
    rw [← liftGenLp_sub, norm_liftGenLp]
  simp_rw [key]
  simpa using h.const_mul (Real.sqrt (cVE g).toReal)

/-- **Consumer, value lift:** `φₙ → φ` gives `Lη φₙ → Lη φ` in `L²(spatialMeasure)`. -/
theorem tendsto_liftVLp (hb : AdmissibleBump η) {φ : ℕ → Lp ℝ 2 σplus} {φlim : Lp ℝ 2 σplus}
    (h : Tendsto φ atTop (𝓝 φlim)) :
    Tendsto (fun n => liftVLp hb (φ n)) atTop (𝓝 (liftVLp hb φlim)) := by
  unfold liftVLp
  exact tendsto_liftGenLp _ _ h

/-- **Consumer, derivative lift:** `φₙ → φ` gives `Dη φₙ → Dη φ` in `L²(spatialMeasure)`. -/
theorem tendsto_liftDLp (hb : AdmissibleBump η) {φ : ℕ → Lp ℝ 2 σplus} {φlim : Lp ℝ 2 σplus}
    (h : Tendsto φ atTop (𝓝 φlim)) :
    Tendsto (fun n => liftDLp hb (φ n)) atTop (𝓝 (liftDLp hb φlim)) := by
  unfold liftDLp
  exact tendsto_liftGenLp _ _ h

theorem liftVLp_sub (hb : AdmissibleBump η) (φ ψ : Lp ℝ 2 σplus) :
    liftVLp hb (φ - ψ) = liftVLp hb φ - liftVLp hb ψ := liftGenLp_sub _ _ φ ψ

theorem liftDLp_sub (hb : AdmissibleBump η) (φ ψ : Lp ℝ 2 σplus) :
    liftDLp hb (φ - ψ) = liftDLp hb φ - liftDLp hb ψ := liftGenLp_sub _ _ φ ψ

end KWAngularShellLift

#print axioms KWAngularShellLift.liftGenLp_sub
#print axioms KWAngularShellLift.tendsto_liftVLp
#print axioms KWAngularShellLift.tendsto_liftDLp

import A1UniformBound

/-! Regularity of the actual aligned difference coefficients. The proof
composes the certified finite coefficient polynomial with the actual inverse
Jacobian jets and reconstructed fields. No coefficient measurability or
coefficient estimate is assumed. -/
noncomputable section
namespace KWA3CoefficientRegularity
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWA1JetCoefficients KWA1ScaledAlgebra KWA1ScaledPolynomial
open KWA1Geometry KWA1GeometryInverse KWTargetJointApproximation
open MeasureTheory Set
open scoped ContDiff
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

/-- The actual coefficient map is smooth at every positive-height point,
uniformly for amplitudes in one closed small ball. Only scalar smoothness
is needed here; no PDE or boundary estimate is used for this local result. -/
theorem small_difference_smooth (d:Data) (hd:ValidData d) (hs:ScalarSmooth d) :
    ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude, amplitudeSize s≤rho → ∀p:Point,
      p∈halfSpace → ContDiffAt ℝ (∞:WithTop ℕ∞) (differenceCoefficients d s) p := by
  obtain ⟨rm,hrm,hm⟩ := small_matrixJet_smooth d hd
  obtain ⟨ra,hra,ha⟩ := small_joint_approximation d hd hs
  let r := min rm ra/2
  have hr : 0<r := div_pos (lt_min hrm hra) (by norm_num)
  refine ⟨r,hr,?_⟩
  intro s hsn p hp
  have hsm : amplitudeSize s<rm := by
    have hh : r<min rm ra := by dsimp [r]; linarith [lt_min hrm hra]
    exact (hsn.trans_lt hh).trans_le (min_le_left _ _)
  have hsa : amplitudeSize s<ra := by
    have hh : r<min rm ra := by dsimp [r]; linarith [lt_min hrm hra]
    exact (hsn.trans_lt hh).trans_le (min_le_right _ _)
  have hF : ContDiff ℝ (∞:WithTop ℕ∞) (alignment d s) :=
    (joint_alignment_smooth d hd).comp (contDiff_const.prodMk contDiff_id)
  have hpF : alignment d s p∈halfSpace := by
    change 0<alignment d s p 3
    rw [alignment_height]
    exact hp
  have hmatrix : ContDiffAt ℝ (∞:WithTop ℕ∞) (matrixJet d s) p :=
    (hm s hsm p).comp p (contDiffAt_const.prodMk contDiffAt_id)
  have hbackground : ContDiffAt ℝ (∞:WithTop ℕ∞)
      (fun q:Point => q 3 • correctionValue (approximation d s) (alignment d s q)) p :=
    by
      have hc : ContDiffAt ℝ (∞:WithTop ℕ∞)
          (fun q:Point => (s,alignment d s q)) p :=
        contDiffAt_const.prodMk hF.contDiffAt
      have hb := (ha s hsa (alignment d s p) hpF).comp p hc
      exact (contDiff_apply ℝ ℝ 3).contDiffAt.smul hb
  have hactual : ContDiffAt ℝ (∞:WithTop ℕ∞) (actualInput d s) p :=
    hmatrix.fst.prodMk (hmatrix.snd.fst.prodMk (hmatrix.snd.snd.prodMk hbackground))
  have hstatic : ContDiffAt ℝ (∞:WithTop ℕ∞)
      (fun q:Point => q 3 • correctionValue (staticBackground d) q) p :=
    (contDiff_apply ℝ ℝ 3).contDiffAt.smul (static_smooth_at d hs p hp)
  have hreference : ContDiffAt ℝ (∞:WithTop ℕ∞) (referenceInput d) p :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk hstatic))
  have he : differenceCoefficients d s = fun q =>
      evaluate (actualInput d s q)-evaluate (referenceInput d q) :=
    funext (actual_scaled_difference d s)
  rw [he]
  exact (evaluate_smooth.contDiffAt.comp p hactual).sub
    (evaluate_smooth.contDiffAt.comp p hreference)

/-- Continuity is asserted on the entire open half-space. Almost-everywhere
strong measurability uses its actual restricted Lebesgue measure; nothing is
claimed about arbitrary totalized coefficients on the excluded boundary. -/
theorem small_difference_regular (d:Data) (hd:ValidData d) (hs:ScalarSmooth d) :
    ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude, amplitudeSize s≤rho →
      ContinuousOn (differenceCoefficients d s) halfSpace ∧
      AEStronglyMeasurable (differenceCoefficients d s) halfSpaceMeasure := by
  obtain ⟨r,hr,h⟩ := small_difference_smooth d hd hs
  refine ⟨r,hr,?_⟩
  intro s hs'
  have hc : ContinuousOn (differenceCoefficients d s) halfSpace := by
    intro p hp
    exact (h s hs' p hp).continuousAt.continuousWithinAt
  have hH : MeasurableSet (halfSpace:Set Point) :=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  exact ⟨hc,hc.aestronglyMeasurable hH⟩

/-- The actual weighted coefficient shear is continuous at every positive
height. The same amplitude radius works for all real weight exponents; the
denominator is derived nonzero from the half-space, not supplied as a premise. -/
theorem small_weighted_difference_regular (d:Data) (hd:ValidData d) (hs:ScalarSmooth d) :
    ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude, amplitudeSize s≤rho → ∀nu:ℝ,
      ContinuousOn (KWA1IntegralWeight.conjugatedCoefficients nu
        (differenceCoefficients d s)) halfSpace ∧
      AEStronglyMeasurable (KWA1IntegralWeight.conjugatedCoefficients nu
        (differenceCoefficients d s)) halfSpaceMeasure := by
  obtain ⟨r,hr,h⟩ := small_difference_regular d hd hs
  refine ⟨r,hr,?_⟩
  intro s hs' nu
  have hq : ContinuousOn (fun p:Point => nu/(1+p 3)) halfSpace := by
    apply ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuous_apply 3).continuousOn)
    intro p hp
    have hy : 0<p 3 := hp
    positivity
  have hshear : ContinuousOn (fun p:Point => KWA1IntegralWeight.jetShear (nu/(1+p 3)))
      halfSpace := continuousOn_const.add (hq.smul continuousOn_const)
  have hc : ContinuousOn (KWA1IntegralWeight.conjugatedCoefficients nu
      (differenceCoefficients d s)) halfSpace := (h s hs').1.clm_comp hshear
  have hH : MeasurableSet (halfSpace:Set Point) :=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  exact ⟨hc,hc.aestronglyMeasurable hH⟩

end KWA3CoefficientRegularity

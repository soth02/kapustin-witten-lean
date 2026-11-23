import Input2RealTemporalFubini048
import Input2RealFrameUnchangedApplication048
import Input2RealTemporalProductAbsolute048
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace ComplexInnerProductSpace RealInnerProductSpace
namespace Input2RealTemporalZeroAssembly048

/-- Original real-test P2b, with only the original StaticOrth guard. -/
theorem original (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (f : KWA3OutputL2.OutputL2)
    (hf : KWSzaD7251.StaticOrth d hs f)
    (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (w : KWHx612.testSpace) (hw : ∀ x rk, (w.val x rk).im = 0) :
    let E := KWSzaHtail258.Carrier KWSeamm280.muX
    let a : E := KWHx644.testEquiv w
    let b : E := KWHx644.T_d d hs (KWHx644.testEquiv w)
    let g : Lp E 2 (volume : Measure ℝ) :=
      KWSzaHtail258.repOf KWSeamm280.muX KWJPrime345.Jp f
    let G : ℝ → E := g
    let Y : ℝ → E := fun t => ((deriv phi t : ℝ) : ℂ) • a + (phi t : ℂ) • b
    let H : ℝ × KWSeamm280.X3 → KWSzaHtail258.CValue := fun tx => KWSzaHxJ2282.piTCLM
      ((f : KWTargetPerturbation.Point → KWA3OutputL2.OutputValue) (KWSeamm280.eT.symm tx))
    let Z : ℝ × KWSeamm280.X3 → KWSzaHtail258.CValue := fun tx =>
      ((deriv phi tx.1 : ℝ) : ℂ) • w.val tx.2 +
        (phi tx.1 : ℂ) • KWHx608.action603 d w.val tx.2
    let K : ℝ × KWSeamm280.X3 → ℂ := fun tx => ⟪H tx, Z tx⟫_ℂ
    let L : ℝ → ℂ := fun t => ⟪G t, Y t⟫_ℂ
    Integrable L (volume : Measure ℝ) ∧ (∫ t, L t ∂(volume : Measure ℝ)) = 0 := by
  dsimp only
  refine ⟨Input2RealTemporalProductAbsolute048.temporal_integrable d hs f phi hphi hc w, ?_⟩
  rw [(Input2RealTemporalFubini048.original d hs f phi hphi hc w hw).2]
  let u := KWPTestProduct369.prodCorr phi (KWHx608.liftReal603 w.val)
  let r : KWTargetPerturbation.Point → ℝ := fun p =>
    ⟪(f : KWTargetPerturbation.Point → KWA3OutputL2.OutputValue) p,
      KWA3OutputL2.pack (KWA1Operator.staticLinear d u p)⟫_ℝ
  have hu : KWA2CoreSobolev.Core u :=
    Input2RealProductStaticOrth024.product_core phi hphi hc w.val w.property
  have hr : Integrable r KWTargetEnergy.halfSpaceMeasure ∧
      (∫ p, r p ∂KWTargetEnergy.halfSpaceMeasure) = 0 :=
    Input2RealProductStaticOrth024.core_pairing d hs f hf u hu
  have hd := Input2RealFrameUnchangedApplication048.original_application d hs f phi hphi hc w hw
  calc
    _ = ∫ tx, (r (KWSeamm280.eT.symm tx) : ℂ)
        ∂((volume : Measure ℝ).prod KWSeamm280.muX) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hd
    _ = ∫ p, (r p : ℂ) ∂KWTargetEnergy.halfSpaceMeasure :=
      (KWSeamm280.eT_mp.symm KWSeamm280.eT).integral_comp' (fun p => (r p : ℂ))
    _ = ((∫ p, r p ∂KWTargetEnergy.halfSpaceMeasure : ℝ) : ℂ) := integral_ofReal
    _ = 0 := by rw [hr.2]; rfl

end Input2RealTemporalZeroAssembly048

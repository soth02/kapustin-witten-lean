import Input2RealProductSignedDictionary048
set_option autoImplicit false
noncomputable section
namespace Input2RealFrameUnchangedApplication048
open MeasureTheory
open scoped ContDiff RealInnerProductSpace InnerProductSpace

theorem original_application
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (f : KWA3OutputL2.OutputL2) (phi : ℝ → ℝ)
    (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (w : KWHx612.testSpace) (hw : ∀ x rk, (w.val x rk).im = 0) :
    let E := KWSzaHtail258.Carrier KWSeamm280.muX
    let a : E := (KWHx644.testEquiv w : E)
    let b : E := KWHx644.T_d d hs (KWHx644.testEquiv w)
    let g : Lp E 2 (volume : Measure ℝ) :=
      KWSzaHtail258.repOf KWSeamm280.muX KWJPrime345.Jp f
    let G : ℝ → E := g
    let Y : ℝ → E := fun t => ((deriv phi t : ℝ) : ℂ) • a + (phi t : ℂ) • b
    let H : ℝ × KWSeamm280.X3 → KWSzaHtail258.CValue := fun tx =>
      KWSzaHxJ2282.piTCLM ((f : KWTargetPerturbation.Point → KWA3OutputL2.OutputValue)
        (KWSeamm280.eT.symm tx))
    let Z : ℝ × KWSeamm280.X3 → KWSzaHtail258.CValue := fun tx =>
      ((deriv phi tx.1 : ℝ) : ℂ) • w.val tx.2 +
        (phi tx.1 : ℂ) • KWHx608.action603 d w.val tx.2
    let K : ℝ × KWSeamm280.X3 → ℂ := fun tx => ⟪H tx,Z tx⟫_ℂ
    let L : ℝ → ℂ := fun t => ⟪G t,Y t⟫_ℂ
    let u := KWPTestProduct369.prodCorr phi (KWHx608.liftReal603 w.val)
    let r : KWTargetPerturbation.Point → ℝ := fun p =>
      ⟪(f : KWTargetPerturbation.Point → KWA3OutputL2.OutputValue) p,
        KWA3OutputL2.pack (KWA1Operator.staticLinear d u p)⟫_ℝ
    ∀ tx, K tx = (r (KWSeamm280.eT.symm tx) : ℂ) :=
  Input2RealProductSignedDictionary048.pointwise_dictionary d hs f phi hphi hc w hw

end Input2RealFrameUnchangedApplication048

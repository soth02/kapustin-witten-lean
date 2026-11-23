import PTestProduct369

set_option autoImplicit false
noncomputable section
namespace KWPTestConsumer369
open KWTargetPerturbation KWTargetApproximation KWStaticKWDerivatives
open KWA3StaticTimeSplit KWPTestProduct369

/-- P2a-facing supply of the unchanged P1a conjunction; no StaticOrth premise. -/
theorem P1a_for_P2a (φ : ℝ → ℝ) (w : Correction)
    (hφ : Differentiable ℝ φ)
    (ha : ∀ i k, Differentiable ℝ (fun p => w.1 p i k))
    (hb : ∀ i k, Differentiable ℝ (fun p => w.2 p i k))
    (d : Data) (p : KWStaticKWDerivatives.Point) :
    transverseAt d (prodCorr φ w) p = φ (p 0) • transverseAt d w p ∧
    timeDerivative (prodCorr φ w) p =
      deriv φ (p 0) • ![w.1 p 0, w.1 p 1, w.1 p 2, w.1 p 3,
        w.2 p 0, w.2 p 1, w.2 p 2, w.2 p 3] + φ (p 0) • timeDerivative w p :=
  P1a φ w hφ ha hb d p

end KWPTestConsumer369

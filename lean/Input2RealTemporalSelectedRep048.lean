import Adapter644R277
import JPrime345R277

set_option autoImplicit false
noncomputable section

namespace Input2RealTemporalSelectedRep048
open MeasureTheory KWSzaHtail258 KWSeamm280
open scoped ContDiff ComplexInnerProductSpace

/-- The sum is formed in the quotient before its representative is selected.
This helper works for arbitrary complex coefficients and arbitrary tests. -/
theorem test_sum_rep (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (w : KWHx612.testSpace) (c e : ℂ) :
    ((c • (KWHx644.testEquiv w : Carrier muX) +
      e • KWHx644.T_d d hs (KWHx644.testEquiv w) : Carrier muX) : X3 → CValue)
      =ᵐ[muX] fun x => c • w.val x + e • KWHx608.action603 d w.val x := by
  have ha : ((KWHx644.testEquiv w : Carrier muX) : X3 → CValue) =ᵐ[muX] w.val := by
    change KWHx612.q w.val w.property =ᵐ[muX] w.val
    exact KWHx612.q_rep w.val w.property
  filter_upwards [Lp.coeFn_add
      (c • (KWHx644.testEquiv w : Carrier muX))
      (e • KWHx644.T_d d hs (KWHx644.testEquiv w)),
    Lp.coeFn_smul c (KWHx644.testEquiv w : Carrier muX),
    Lp.coeFn_smul e (KWHx644.T_d d hs (KWHx644.testEquiv w)),
    ha, KWHx644.T_d_rep d hs w] with x hadd hc he hwa hwb
  change ((c • (KWHx644.testEquiv w : Carrier muX) +
      e • KWHx644.T_d d hs (KWHx644.testEquiv w) : Carrier muX) : X3 → CValue) x = _
  calc
    _ = ((c • (KWHx644.testEquiv w : Carrier muX) : Carrier muX) : X3 → CValue) x +
        ((e • KWHx644.T_d d hs (KWHx644.testEquiv w) : Carrier muX) : X3 → CValue) x := hadd
    _ = c • w.val x + e • KWHx608.action603 d w.val x := by
      change _ = c • w.val x + e • KWHx608.action603 d w.val x
      rw [hc, he]
      change c • ((KWHx644.testEquiv w : Carrier muX) : X3 → CValue) x +
        e • ((KWHx644.T_d d hs (KWHx644.testEquiv w) : Carrier muX) : X3 → CValue) x = _
      rw [hwa, hwb]

/-- Corrected output law, retaining the order of the two a.e. quantifiers. -/
theorem output_rep (f : KWA3OutputL2.OutputL2) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      (((repOf muX KWJPrime345.Jp f : ℝ → Carrier muX) t : Carrier muX) : X3 → CValue)
        =ᵐ[muX] fun x => KWSzaHxJ2282.piTCLM
          ((f : KWTargetPerturbation.Point → KWA3OutputL2.OutputValue) (eT.symm (t, x))) := by
  rw [KWJPrime345.repOf_Jp]
  filter_upwards [
    (ContinuousLinearMap.compLpL 2 muX KWSzaHxJ2282.piTCLM).coeFn_compLp
      (KWJPrime345.J0 f), KWJPrime345.J0_fibre f] with t ht hf
  change (((((ContinuousLinearMap.compLpL 2 muX KWSzaHxJ2282.piTCLM).compLp
      (KWJPrime345.J0 f)) : ℝ → Carrier muX) t : Carrier muX) : X3 → CValue) =ᵐ[muX] _
  rw [ht]
  filter_upwards [KWSzaHxJ2282.piTCLM.coeFn_compLp
      ((KWJPrime345.J0 f : ℝ → Lp KWA3OutputL2.OutputValue 2 muX) t), hf] with x hx hfx
  change (KWSzaHxJ2282.piTCLM.compLp
      ((KWJPrime345.J0 f : ℝ → Lp KWA3OutputL2.OutputValue 2 muX) t)) x = _
  rw [hx, hfx]

/-- The exact RT-REP target. Smoothness, support and reality are retained
for the original consumer telescope; the representative laws are stronger. -/
theorem selected_fibres (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (f : KWA3OutputL2.OutputL2)
    (phi : ℝ → ℝ) (_hphi : ContDiff ℝ ∞ phi) (_hc : HasCompactSupport phi)
    (w : KWHx612.testSpace) (_hr : ∀ x rk, (w.val x rk).im = 0) :
    let E := Carrier muX
    let a : E := KWHx644.testEquiv w
    let b : E := KWHx644.T_d d hs (KWHx644.testEquiv w)
    let g : Lp E 2 (volume : Measure ℝ) := repOf muX KWJPrime345.Jp f
    let G : ℝ → E := g
    let Y : ℝ → E := fun t => ((deriv phi t : ℝ) : ℂ) • a + (phi t : ℂ) • b
    let H : ℝ × X3 → CValue := fun tx => KWSzaHxJ2282.piTCLM
      ((f : KWTargetPerturbation.Point → KWA3OutputL2.OutputValue) (eT.symm tx))
    let Z : ℝ × X3 → CValue := fun tx => ((deriv phi tx.1 : ℝ) : ℂ) • w.val tx.2 +
      (phi tx.1 : ℂ) • KWHx608.action603 d w.val tx.2
    let K : ℝ × X3 → ℂ := fun tx => @inner ℂ _ _ (H tx) (Z tx)
    let L : ℝ → ℂ := fun t => @inner ℂ _ _ (G t) (Y t)
    (∀ t, ((Y t : E) : X3 → CValue) =ᵐ[muX] fun x => Z (t, x)) ∧
    (∀ᵐ t ∂(volume : Measure ℝ), ((G t : E) : X3 → CValue) =ᵐ[muX] fun x => H (t, x)) := by
  dsimp only
  constructor
  · intro t
    exact test_sum_rep d hs w ((deriv phi t : ℝ) : ℂ) (phi t : ℂ)
  · exact output_rep f

end Input2RealTemporalSelectedRep048

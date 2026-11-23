import Input2RealTemporalSelectedRep048
import Input2RealTemporalProductAbsolute048

set_option autoImplicit false
noncomputable section
open MeasureTheory KWSzaHtail258 KWSeamm280
open scoped ContDiff InnerProductSpace ComplexInnerProductSpace
namespace Input2RealTemporalFubini048

/-- The original-telescope fibre identity. The sum is in the quotient E,
and the output exceptional set is in time before the spatial substitution. -/
theorem fibres (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (f : KWA3OutputL2.OutputL2)
    (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (w : KWHx612.testSpace) (hw : ∀ x rk, (w.val x rk).im = 0) :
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
    let K : ℝ × X3 → ℂ := fun tx => ⟪H tx, Z tx⟫_ℂ
    let L : ℝ → ℂ := fun t => ⟪G t, Y t⟫_ℂ
    ∀ᵐ t ∂(volume : Measure ℝ), L t = ∫ x, K (t, x) ∂muX := by
  dsimp only
  have hr := Input2RealTemporalSelectedRep048.selected_fibres d hs f phi hphi hc w hw
  dsimp only at hr
  filter_upwards [hr.2] with t ht
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht, hr.1 t] with x hx hy
  rw [hx, hy]

/-- Actual integral transport, not a zero assertion. Product convergence is
supplied independently by RT-ABS before invoking Fubini. -/
theorem original (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (f : KWA3OutputL2.OutputL2)
    (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (w : KWHx612.testSpace) (hw : ∀ x rk, (w.val x rk).im = 0) :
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
    let K : ℝ × X3 → ℂ := fun tx => ⟪H tx, Z tx⟫_ℂ
    let L : ℝ → ℂ := fun t => ⟪G t, Y t⟫_ℂ
    (∀ᵐ t ∂(volume : Measure ℝ), L t = ∫ x, K (t, x) ∂muX) ∧
      (∫ t, L t ∂(volume : Measure ℝ)) =
        ∫ tx, K tx ∂((volume : Measure ℝ).prod muX) := by
  dsimp only
  have hf := fibres d hs f phi hphi hc w hw
  dsimp only at hf
  refine ⟨hf, ?_⟩
  calc
    _ = ∫ t, ∫ x, ⟪KWSzaHxJ2282.piTCLM
        ((f : KWTargetPerturbation.Point → KWA3OutputL2.OutputValue) (eT.symm (t, x))),
        ((deriv phi t : ℝ) : ℂ) • w.val x +
          (phi t : ℂ) • KWHx608.action603 d w.val x⟫_ℂ ∂muX ∂(volume : Measure ℝ) :=
      integral_congr_ae hf
    _ = _ := (integral_prod _
      (Input2RealTemporalProductAbsolute048.product_integrable d hs f phi hphi hc w)).symm

end Input2RealTemporalFubini048

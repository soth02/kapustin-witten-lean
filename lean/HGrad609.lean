import Potential459
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace KWHGrad609
open KWP7Ball459

/-- Byte-level restatement (own formulation) of 578 PROOF.md:11-13 SolidBallMean578;
finite real volume, Bochner set integral. NOT assumed by any theorem below. -/
noncomputable def SolidBallMean578 : Prop :=
  ∀ (v : Space → ℝ), HarmonicBall v → ∀ (a : Space) (t : ℝ), 0 < t → ‖a‖ + t < 1 →
    ∫ x in Metric.ball a t, v x = (volume (Metric.ball a t)).toReal * v a

/-- 592/589 S2 (E2) chord identity, one-dimensional: with weight q(s) = (b^2 - s^2)/2,
∫_{-b}^{b} (-s f'(s) + q(s) f''(s)) ds = 0. -/
theorem chord_ftc (f' f'' : ℝ → ℝ) (b : ℝ)
    (hd : ∀ s ∈ Set.uIcc (-b) b, HasDerivAt f' (f'' s) s)
    (hint : IntervalIntegrable (fun s => -s * f' s + (b ^ 2 - s ^ 2) / 2 * f'' s)
      volume (-b) b) :
    ∫ s in (-b)..b, (-s * f' s + (b ^ 2 - s ^ 2) / 2 * f'' s) = 0 := by
  have hG : ∀ s ∈ Set.uIcc (-b) b,
      HasDerivAt (fun s => (b ^ 2 - s ^ 2) / 2 * f' s)
        (-s * f' s + (b ^ 2 - s ^ 2) / 2 * f'' s) s := by
    intro s hs
    have hq : HasDerivAt (fun s : ℝ => (b ^ 2 - s ^ 2) / 2) (-s) s := by
      have h := ((hasDerivAt_pow 2 s).const_sub (b ^ 2)).div_const 2
      convert h using 1
      push_cast; ring
    convert hq.mul (hd s hs) using 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  ring

/-- C2 mutant: the literal `3 * M` of HarmonicGradientProp replaced by `M / 2`. -/
noncomputable def HarmonicGradientHalf609 : Prop :=
  ∀ (v : Space → ℝ) (M : ℝ), 0 ≤ M → HarmonicBall v →
    (∀ x ∈ Metric.closedBall (0 : Space) 1, |v x| ≤ M) →
    ‖fderiv ℝ v 0‖ ≤ M / 2

-- Owned re-proofs (no 459 theorem is used; only the 459 definitions coord, lap, axis).
theorem coord_deriv609 (x : Space) : fderiv ℝ coord x = coord :=
  coord.fderiv

theorem coord_lap609 (x : Space) : lap coord x = 0 := by
  have h : fderiv ℝ (coord : Space → ℝ) = fun _ => coord := funext coord_deriv609
  simp [lap, h]

theorem coord_norm609 : ‖coord‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simpa [coord] using (PiLp.norm_apply_le x (0 : Fin 3))
  · have h := coord.le_opNorm (axis 0)
    simpa [coord, axis, EuclideanSpace.norm_single] using h

theorem coord_harmonic609 : HarmonicBall coord :=
  ⟨coord.continuous.continuousOn, coord.contDiff.contDiffOn, fun x _ => coord_lap609 x⟩

theorem coord_bound609 : ∀ x ∈ Metric.closedBall (0 : Space) 1, |coord x| ≤ 1 := by
  intro x hx
  have h : ‖x‖ ≤ 1 := by simpa using hx
  have hx0 : |coord x| ≤ ‖x‖ := by
    simpa [coord, Real.norm_eq_abs] using (PiLp.norm_apply_le x (0 : Fin 3))
  exact hx0.trans h

theorem coord_fderiv_norm609 : ‖fderiv ℝ coord 0‖ = 1 := by
  rw [coord_deriv609, coord_norm609]

/-- C2 (premise-free): the M/2 mutant is false at the linear harmonic function x0. -/
theorem half_mutant_false : ¬ HarmonicGradientHalf609 := by
  intro h
  have := h coord 1 zero_le_one coord_harmonic609 coord_bound609
  rw [coord_fderiv_norm609] at this
  norm_num at this

/-- C2 premise-free companion: not (Target and Mutant). -/
theorem not_target_and_half : ¬ (HarmonicGradientProp ∧ HarmonicGradientHalf609) :=
  fun h => half_mutant_false h.2

/-- C3 (PREMISE-CONDITIONAL; labelled): the target applied to the nonconstant harmonic x0. -/
theorem target_at_coord (hH : HarmonicGradientProp) : ‖fderiv ℝ coord 0‖ ≤ 3 * 1 :=
  hH coord 1 zero_le_one coord_harmonic609 coord_bound609

end KWHGrad609

#print axioms KWHGrad609.chord_ftc
#print axioms KWHGrad609.half_mutant_false
#print axioms KWHGrad609.not_target_and_half
#print axioms KWHGrad609.target_at_coord
#print axioms KWHGrad609.coord_harmonic609

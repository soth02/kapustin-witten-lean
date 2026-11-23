import CBoxPoincare

/-! # Half-line Hardy inequality on a radial core interval

`FINITE_FACE_ESTIMATE_012.md` §2 names "half-line Hardy controls `V/R`" as one of
the model estimates used to derive the charge-one transverse estimate (4),
`‖w‖_{E₃} ≤ C₁‖H₁w‖₂`, which feeds the compact-error estimate.

Neither the project's Lean corpus nor the pinned Mathlib contains it.  This file
proves it in the radial core setting: a smooth field vanishing at both ends of a
positive interval.  Compact support inside `(0,∞)` supplies those two boundary
conditions exactly.

Constant: the sharp `4`.  The proof uses the exact integration-by-parts identity
and a *pointwise* Young inequality, so no integral Cauchy–Schwarz is needed.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace KWCHalfLineHardy

open MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

variable {V : ℝ → ℝ}

/-- The exact derivative used for integration by parts, valid off the origin. -/
theorem hasDerivAt_sq_div (hV : ∀ x, HasDerivAt V (deriv V x) x) {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (fun x => (V x) ^ 2 / x)
      (2 * V R * deriv V R / R - (V R / R) ^ 2) R := by
  have hnum : HasDerivAt (fun x => (V x) ^ 2) (2 * V R * deriv V R) R := by
    have := (hV R).pow 2
    convert this using 1; ring
  have h := hnum.div (hasDerivAt_id R) hR
  convert h using 1
  field_simp
  ring

/-- Positivity on the interval, from a positive left endpoint. -/
theorem ne_zero_of_mem {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) :
    ∀ x ∈ uIcc c d, x ≠ 0 := by
  intro x hx
  rw [uIcc_of_le hcd] at hx
  exact ne_of_gt (lt_of_lt_of_le hc hx.1)

/-- **Integration by parts.**  With the field vanishing at both ends of a positive
interval, the Hardy integrand equals the cross term. -/
theorem hardy_ibp (hV : ContDiff ℝ (∞ : WithTop ℕ∞) V)
    {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hVc : V c = 0) (hVd : V d = 0) :
    (∫ R in c..d, (V R / R) ^ 2) = ∫ R in c..d, 2 * V R * deriv V R / R := by
  have hd : ∀ x, HasDerivAt V (deriv V x) x := fun x =>
    (hV.differentiable (by simp) x).hasDerivAt
  have hVcont : Continuous V := hV.continuous
  have hdcont : Continuous (deriv V) := hV.continuous_deriv (by simp)
  have hne := ne_zero_of_mem hc hcd
  have hA : ContinuousOn (fun R : ℝ => 2 * V R * deriv V R / R) (uIcc c d) :=
    (((continuous_const.mul hVcont).mul hdcont).continuousOn).div continuousOn_id hne
  have hB : ContinuousOn (fun R : ℝ => (V R / R) ^ 2) (uIcc c d) :=
    ((hVcont.continuousOn).div continuousOn_id hne).pow 2
  have hFTC : (∫ R in c..d, (2 * V R * deriv V R / R - (V R / R) ^ 2))
      = (V d) ^ 2 / d - (V c) ^ 2 / c :=
    integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_sq_div hd (hne x hx))
      ((hA.sub hB).intervalIntegrable)
  rw [hVc, hVd] at hFTC
  rw [intervalIntegral.integral_sub hA.intervalIntegrable hB.intervalIntegrable] at hFTC
  simp at hFTC
  linarith

/-- **Half-line Hardy inequality, sharp constant 4.** -/
theorem hardy (hV : ContDiff ℝ (∞ : WithTop ℕ∞) V)
    {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hVc : V c = 0) (hVd : V d = 0) :
    (∫ R in c..d, (V R / R) ^ 2) ≤ 4 * ∫ R in c..d, (deriv V R) ^ 2 := by
  have hVcont : Continuous V := hV.continuous
  have hdcont : Continuous (deriv V) := hV.continuous_deriv (by simp)
  have hne := ne_zero_of_mem hc hcd
  have hA : ContinuousOn (fun R : ℝ => 2 * V R * deriv V R / R) (uIcc c d) :=
    (((continuous_const.mul hVcont).mul hdcont).continuousOn).div continuousOn_id hne
  have hB : ContinuousOn (fun R : ℝ => (V R / R) ^ 2) (uIcc c d) :=
    ((hVcont.continuousOn).div continuousOn_id hne).pow 2
  have hC : ContinuousOn (fun R : ℝ => (1/2) * (V R / R) ^ 2 + 2 * (deriv V R) ^ 2) (uIcc c d) :=
    ((continuousOn_const.mul hB).add (continuousOn_const.mul (hdcont.continuousOn.pow 2)))
  -- pointwise Young: 2xy ≤ (1/2)x² + 2y², since (1/2)(x-2y)² ≥ 0
  have hpt : ∀ R ∈ uIcc c d,
      2 * V R * deriv V R / R ≤ (1/2) * (V R / R) ^ 2 + 2 * (deriv V R) ^ 2 := by
    intro R hR
    have hsq : (0:ℝ) ≤ (1/2) * ((V R / R) - 2 * deriv V R) ^ 2 := by positivity
    have hexp : 2 * V R * deriv V R / R = 2 * (V R / R) * deriv V R := by
      field_simp
    nlinarith [hsq]
  have hmono : (∫ R in c..d, 2 * V R * deriv V R / R)
      ≤ ∫ R in c..d, ((1/2) * (V R / R) ^ 2 + 2 * (deriv V R) ^ 2) := by
    apply intervalIntegral.integral_mono_on hcd hA.intervalIntegrable hC.intervalIntegrable
    intro x hx
    exact hpt x (by rw [uIcc_of_le hcd]; exact hx)
  rw [intervalIntegral.integral_add (continuousOn_const.mul hB).intervalIntegrable
    (continuousOn_const.mul (hdcont.continuousOn.pow 2)).intervalIntegrable,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hIBP := hardy_ibp hV hc hcd hVc hVd
  rw [hIBP] at hmono ⊢
  linarith

end KWCHalfLineHardy

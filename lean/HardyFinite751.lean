import AnalyticShapes713
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Finite-interval scalar Hardy estimates. No closed 713 row is assumed.
The left primitive value is zero; the right endpoint is unrestricted.
The missing arbitrary-L2 / half-space passage is deliberately not asserted. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set intervalIntegral
open scoped Topology
namespace KerRealStep5HardyPrimitiveFlux751

/-- Energy estimate from a nonnegative endpoint term and the exact derivative
`Q' = 2FG - m F²`. This uses Young's inequality and FTC only. -/
theorem finite_energy_bound {c d m : ℝ} {F G Q : ℝ → ℝ}
    (hcd : c ≤ d) (hm : 0 < m)
    (hF : ContinuousOn F (uIcc c d)) (hG : ContinuousOn G (uIcc c d))
    (hQ : ∀ x ∈ uIcc c d, HasDerivAt Q (2 * F x * G x - m * (F x)^2) x)
    (hQc : Q c = 0) (hQd : 0 ≤ Q d) :
    (∫ x in c..d, (F x)^2) ≤ (4 / m^2) * ∫ x in c..d, (G x)^2 := by
  have hA := hF.pow 2
  have hB := hG.pow 2
  have hC : ContinuousOn (fun x => 2 * F x * G x) (uIcc c d) :=
    (continuousOn_const.mul hF).mul hG
  have hD : ContinuousOn (fun x => m * (F x)^2) (uIcc c d) := continuousOn_const.mul hA
  have hi := integral_eq_sub_of_hasDerivAt hQ (hC.sub hD).intervalIntegrable
  rw [intervalIntegral.integral_sub hC.intervalIntegrable hD.intervalIntegrable,
    intervalIntegral.integral_const_mul, hQc, sub_zero] at hi
  have hY : ∀ x : ℝ, 2 * F x * G x ≤ (m / 2) * (F x)^2 + (2 / m) * (G x)^2 := by
    intro x
    have hs := sq_nonneg (m * F x - 2 * G x)
    have he : (m / 2) * (F x)^2 + (2 / m) * (G x)^2 - 2 * F x * G x =
        (m * F x - 2 * G x)^2 / (2 * m) := by field_simp; ring
    have hp : 0 ≤ (m * F x - 2 * G x)^2 / (2 * m) := div_nonneg hs (by positivity)
    linarith
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hcd hC.intervalIntegrable
    ((continuousOn_const.mul hA).add (continuousOn_const.mul hB)).intervalIntegrable
    (fun x _ => hY x)
  rw [intervalIntegral.integral_add (continuousOn_const.mul hA).intervalIntegrable
    (continuousOn_const.mul hB).intervalIntegrable,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hnon : 0 ≤ (∫ x in c..d, 2 * F x * G x) - m * (∫ x in c..d, (F x)^2) := by
    rw [hi]; exact hQd
  calc
    (∫ x in c..d, (F x)^2) ≤ ((2 / m) * ∫ x in c..d, (G x)^2) / (m / 2) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < m / 2)).2 (by linarith)
    _ = (4 / m^2) * ∫ x in c..d, (G x)^2 := by field_simp; ring

/-- Sharp constant 4 on a positive finite interval, with no right-end zero condition. -/
theorem hardy_finite_one {c d : ℝ} {V E : ℝ → ℝ}
    (hc : 0 < c) (hcd : c ≤ d)
    (hV : ContinuousOn V (uIcc c d)) (hE : ContinuousOn E (uIcc c d))
    (hd : ∀ x ∈ uIcc c d, HasDerivAt V (E x) x) (hVc : V c = 0) :
    (∫ x in c..d, (V x / x)^2) ≤ 4 * ∫ x in c..d, (E x)^2 := by
  have hne : ∀ x ∈ uIcc c d, x ≠ 0 := by
    intro x hx; rw [uIcc_of_le hcd] at hx
    exact ne_of_gt (lt_of_lt_of_le hc hx.1)
  have hQ : ∀ x ∈ uIcc c d,
      HasDerivAt (fun t => (V t)^2 / t) (2 * (V x / x) * E x - 1 * (V x / x)^2) x := by
    intro x hx
    have hx0 := hne x hx
    convert ((hd x hx).pow 2).div (hasDerivAt_id x) (hne x hx) using 1 <;>
      field_simp [hx0] <;> ring
  have h := finite_energy_bound (m := 1) hcd (by norm_num)
    (hV.div continuousOn_id hne) hE hQ (by simp [hVc])
    (div_nonneg (sq_nonneg _) (le_of_lt (lt_of_lt_of_le hc hcd)))
  norm_num at h ⊢; exact h

/-- Sharp constant 4/9 for the second weighted primitive on a finite interval. -/
theorem hardy_finite_two {c d : ℝ} {V E : ℝ → ℝ}
    (hc : 0 < c) (hcd : c ≤ d)
    (hV : ContinuousOn V (uIcc c d)) (hE : ContinuousOn E (uIcc c d))
    (hd : ∀ x ∈ uIcc c d, HasDerivAt V (E x) x) (hVc : V c = 0) :
    (∫ x in c..d, (V x / x^2)^2) ≤ (4/9 : ℝ) * ∫ x in c..d, (E x / x)^2 := by
  have hne : ∀ x ∈ uIcc c d, x ≠ 0 := by
    intro x hx; rw [uIcc_of_le hcd] at hx
    exact ne_of_gt (lt_of_lt_of_le hc hx.1)
  have hQ : ∀ x ∈ uIcc c d, HasDerivAt (fun t => (V t)^2 / t^3)
      (2 * (V x / x^2) * (E x / x) - 3 * (V x / x^2)^2) x := by
    intro x hx
    have hx0 := hne x hx
    convert ((hd x hx).pow 2).div ((hasDerivAt_id x).pow 3) (pow_ne_zero _ (hne x hx))
      using 1 <;> field_simp [hx0] <;> ring
  have h := finite_energy_bound (m := 3) hcd (by norm_num)
    (hV.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ (hne x hx)))
    (hE.div continuousOn_id hne) hQ (by simp [hVc])
    (div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt (lt_of_lt_of_le hc hcd)) _))
  norm_num at h ⊢; exact h

/-- The scalar first Hardy operator on continuous sources, with the literal
oriented Bochner interval integral and a positive lower endpoint. -/
theorem hardy_continuous_primitive_one {c d : ℝ} (E : ℝ → ℝ)
    (hc : 0 < c) (hcd : c ≤ d) (hE : Continuous E) :
    (∫ y in c..d, ((∫ s in c..y, E s) / y)^2) ≤
      4 * ∫ y in c..d, (E y)^2 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => ∫ s in c..y, E s) (E y) y := by
    intro y
    exact integral_hasDerivAt_right (hE.intervalIntegrable c y)
      hE.aestronglyMeasurable.stronglyMeasurableAtFilter hE.continuousAt
  exact hardy_finite_one hc hcd (fun y _ => (hd y).continuousAt.continuousWithinAt)
    hE.continuousOn (fun y _ => hd y) (by simp)

/-- The scalar second Hardy operator for continuous sources, same conventions. -/
theorem hardy_continuous_primitive_two {c d : ℝ} (E : ℝ → ℝ)
    (hc : 0 < c) (hcd : c ≤ d) (hE : Continuous E) :
    (∫ y in c..d, ((∫ s in c..y, E s) / y^2)^2) ≤
      (4/9 : ℝ) * ∫ y in c..d, (E y / y)^2 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => ∫ s in c..y, E s) (E y) y := by
    intro y
    exact integral_hasDerivAt_right (hE.intervalIntegrable c y)
      hE.aestronglyMeasurable.stronglyMeasurableAtFilter hE.continuousAt
  exact hardy_finite_two hc hcd (fun y _ => (hd y).continuousAt.continuousWithinAt)
    hE.continuousOn (fun y _ => hd y) (by simp)

end KerRealStep5HardyPrimitiveFlux751

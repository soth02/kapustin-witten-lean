import CircleComplete

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped Real ComplexInnerProductSpace
open MeasureTheory

namespace CircleComplete

theorem orbit_complete {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ℝ → H →L[ℂ] H)
    (hcontinuous : ∀ v : H, Continuous (fun s : ℝ => U s v))
    (hperiodic : Function.Periodic U (2 * Real.pi))
    (hzero : U 0 = ContinuousLinearMap.id ℂ H)
    (x : H)
    (hcoeff : ∀ k : ℤ, (∫ s in (0 : ℝ)..2 * Real.pi,
      Complex.exp (-(k : ℂ) * Complex.I * s) • U s x) = 0) : x = 0 := by
  let f : ℝ → ℂ := fun s => innerSL ℂ x (U s x)
  have hc : Continuous f := (innerSL ℂ x).continuous.comp (hcontinuous x)
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro s
    simp only [f, hperiodic s]
  have hf : ∀ k : ℤ, (∫ s in (0 : ℝ)..2 * Real.pi,
      Complex.exp (-(k : ℂ) * Complex.I * s) * f s) = 0 := by
    intro k
    have hi : IntervalIntegrable (fun s : ℝ =>
        Complex.exp (-(k : ℂ) * Complex.I * s) • U s x) volume 0 (2 * Real.pi) :=
      (Continuous.smul (by fun_prop) (hcontinuous x)).intervalIntegrable _ _
    have he := (innerSL ℂ x).intervalIntegral_comp_comm hi
    simpa only [map_smul, smul_eq_mul, f, hcoeff k, map_zero] using he
  have hv := scalar_zero_at_zero f hc hp hf
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simpa [f, hzero, innerSL_apply] using hv

theorem identity_zero_mode {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] (x : H) :
    (∫ s in (0 : ℝ)..2 * Real.pi,
      Complex.exp (-(0 : ℂ) * Complex.I * s) • x) = (2 * Real.pi) • x := by
  simp

theorem identity_zero_mode_nonzero :
    (∫ s in (0 : ℝ)..2 * Real.pi,
      Complex.exp (-(0 : ℂ) * Complex.I * s) • (1 : ℂ)) ≠ 0 := by
  rw [identity_zero_mode]
  simp only [Complex.real_smul, mul_one, ne_eq, Complex.ofReal_eq_zero]
  positivity

theorem identity_hypotheses :
    (∀ v : ℂ, Continuous (fun _ : ℝ => ContinuousLinearMap.id ℂ ℂ v)) ∧
    Function.Periodic (fun _ : ℝ => ContinuousLinearMap.id ℂ ℂ) (2 * Real.pi) ∧
    (ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.id ℂ ℂ := by
  exact ⟨fun _ => continuous_const, fun _ => rfl, rfl⟩

theorem zero_member : ∀ k : ℤ, (∫ s in (0 : ℝ)..2 * Real.pi,
    Complex.exp (-(k : ℂ) * Complex.I * s) • (0 : ℂ)) = 0 := by
  intro k
  simp

end CircleComplete

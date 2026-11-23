import CAngularCoreUnique

/-! # Sixth batch, annular bridge (polar form): the shell factor `1/ρ` and the Jacobian `ρ²`

Plan 006's annular route lifts an angular profile `φ` on `Splus` to the shell
`1 < ρ < 2` by a radial bump `η`, with the derivative-slot outputs carrying the shell factor
`1/ρ`: `q ↦ η(ρ) φ(u) / ρ`, `ρ = ‖q‖`, `u = q/ρ`.  The accepted polar formula
`lintegral_spatialMeasure_polar` writes every physical `∫` as
`∫_{r>0} r² ∫_{Splus} g(polarR r ω) dσ dr`.  This module proves the **polar-variable form** of
the two shell norm identities the plan lists as a genuine obligation, for an *arbitrary
measurable* angular profile (no smoothness, no support hypothesis, no common cutoff):

* derivative-slot shape: `∫_{r>0} r² ∫_{Splus} (η(r) φ(ω) / r)² dσ dr = (∫_{r>0} η(r)²) · ∫_{Splus} φ² dσ`;
* value shape:            `∫_{r>0} r² ∫_{Splus} (η(r) φ(ω))² dσ dr = (∫_{r>0} r² η(r)²) · ∫_{Splus} φ² dσ`.

The Jacobian `r²` cancels the squared shell factor `1/r²` exactly in the first identity and
survives in the second — this is the `ρ²` normalization the plan asks to resolve first.  Not
proved here: the identification of the Cartesian lift `q ↦ η(‖q‖) φ(q/‖q‖)/‖q‖` with the
polar integrand (inverse polar coordinates), smoothness of the lift, or any derivative identity.
-/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularShellNorm

open MeasureTheory Measure Set Metric Filter
open KWPhysPolar KWAngularCarrier
open scoped ENNReal

variable (η : ℝ → ℝ) (φ : sphere (0 : E3) 1 → ℝ)

/-- Pointwise: for `r ≠ 0`, `r² · (η r · φ ω / r)² = η r² · φ ω²`. -/
theorem sq_shell_cancel {r : ℝ} (hr : r ≠ 0) (x y : ℝ) :
    r ^ 2 * (x * y / r) ^ 2 = x ^ 2 * y ^ 2 := by
  rw [div_pow, mul_pow]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 hr)

/-- **Shell norm identity, derivative-slot shape, polar variables.**  The shell factor `1/r`
is squared against the Jacobian `r²` and cancels: the radial constant is `∫ η²`, not `∫ r² η²`.
Arbitrary measurable `φ`; the inner integral is over the restricted measure `σplus`. -/
theorem lintegral_shell_deriv_polar (hη : Measurable η) (hφ : Measurable φ) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ 2) *
        ∫⁻ ω in Splus, ENNReal.ofReal ((η r * φ ω / r) ^ 2) ∂(volume : Measure E3).toSphere
      = (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (η r ^ 2)) *
          ∫⁻ ω, ENNReal.ofReal (φ ω ^ 2) ∂σplus := by
  have hφ2 : Measurable fun ω => ENNReal.ofReal (φ ω ^ 2) := (hφ.pow_const 2).ennreal_ofReal
  have key : ∀ r ∈ Ioi (0:ℝ), ENNReal.ofReal (r ^ 2) *
      ∫⁻ ω in Splus, ENNReal.ofReal ((η r * φ ω / r) ^ 2) ∂(volume : Measure E3).toSphere
      = ENNReal.ofReal (η r ^ 2) * ∫⁻ ω, ENNReal.ofReal (φ ω ^ 2) ∂σplus := by
    intro r hr
    have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'
    have hpt : ∀ ω, ENNReal.ofReal ((η r * φ ω / r) ^ 2)
        = ENNReal.ofReal ((η r / r) ^ 2) * ENNReal.ofReal (φ ω ^ 2) := by
      intro ω
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      rw [div_pow, div_pow, mul_pow, div_mul_eq_mul_div]
    simp_rw [hpt]
    rw [lintegral_const_mul _ hφ2]
    show ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal ((η r / r) ^ 2) *
        ∫⁻ ω, ENNReal.ofReal (φ ω ^ 2) ∂σplus) = _
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hr0)]
  rw [setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall key)]
  exact lintegral_mul_const _ (hη.pow_const 2).ennreal_ofReal

/-- **Shell norm identity, value shape, polar variables.**  Without the shell factor the
Jacobian survives: the radial constant is `∫ r² η²`. -/
theorem lintegral_shell_value_polar (hη : Measurable η) (hφ : Measurable φ) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ 2) *
        ∫⁻ ω in Splus, ENNReal.ofReal ((η r * φ ω) ^ 2) ∂(volume : Measure E3).toSphere
      = (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ 2 * η r ^ 2)) *
          ∫⁻ ω, ENNReal.ofReal (φ ω ^ 2) ∂σplus := by
  have hφ2 : Measurable fun ω => ENNReal.ofReal (φ ω ^ 2) := (hφ.pow_const 2).ennreal_ofReal
  have key : ∀ r ∈ Ioi (0:ℝ), ENNReal.ofReal (r ^ 2) *
      ∫⁻ ω in Splus, ENNReal.ofReal ((η r * φ ω) ^ 2) ∂(volume : Measure E3).toSphere
      = ENNReal.ofReal (r ^ 2 * η r ^ 2) * ∫⁻ ω, ENNReal.ofReal (φ ω ^ 2) ∂σplus := by
    intro r _
    have hpt : ∀ ω, ENNReal.ofReal ((η r * φ ω) ^ 2)
        = ENNReal.ofReal (η r ^ 2) * ENNReal.ofReal (φ ω ^ 2) := by
      intro ω
      rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
    simp_rw [hpt]
    rw [lintegral_const_mul _ hφ2]
    show ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (η r ^ 2) *
        ∫⁻ ω, ENNReal.ofReal (φ ω ^ 2) ∂σplus) = _
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall key)]
  exact lintegral_mul_const _ ((measurable_id.pow_const 2).mul (hη.pow_const 2)).ennreal_ofReal

end KWAngularShellNorm

#print axioms KWAngularShellNorm.sq_shell_cancel
#print axioms KWAngularShellNorm.lintegral_shell_deriv_polar
#print axioms KWAngularShellNorm.lintegral_shell_value_polar

import Adapter644R277
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false

open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal

namespace Input2LocalKnotMassGlobal324

/-- Exterior globalization of a genuine local inverse-radius mass (accepted 1017
PROOF section 5).  On the complement of `B = {0 < r_c < rho/2}` either `r_c = 0`
(totalized division gives `0`) or `r_c ≥ rho/2`, so the density is dominated by
`(2/rho) * ‖g x‖ ^ 2`, which is integrable because `g ∈ L²`.  Gluing with the
supplied `hlocal` gives global integrability; splitting the integral over `B` and
`Bᶜ` and the identity `‖g‖ ^ 2 = ∫ ‖g x‖ ^ 2` give the bound. -/
theorem global_inverse_radius_of_local
    (g : Carrier muX) (c rho : ℝ) (hrho : 0 < rho)
    (hlocal : IntegrableOn (fun x : X3 =>
      ‖(g : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2))
      {x : X3 |
        0 < Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∧
        Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) < rho / 2} muX) :
    Integrable (fun x : X3 =>
      ‖(g : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) muX ∧
    (∫ x : X3,
      ‖(g : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∂muX) ≤
      (∫ x in {x : X3 |
        0 < Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∧
        Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) < rho / 2},
        ‖(g : X3 → CValue) x‖ ^ 2 /
          Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∂muX) +
      (2 / rho) * ‖g‖ ^ 2 := by
  set r : X3 → ℝ := fun x => Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) with hr_def
  set n : X3 → ℝ := fun x => ‖(g : X3 → CValue) x‖ ^ 2 with hn_def
  set B : Set X3 := {x : X3 | 0 < r x ∧ r x < rho / 2} with hB_def
  have hrc : Continuous r := Real.continuous_sqrt.comp (by fun_prop)
  have hBm : MeasurableSet B :=
    (measurableSet_lt measurable_const hrc.measurable).inter
      (measurableSet_lt hrc.measurable measurable_const)
  -- genuine square integrability of the canonical representative
  have hn : Integrable n muX := (Lp.memLp g).norm.integrable_sq
  have hfm : AEStronglyMeasurable (fun x => n x / r x) muX :=
    (hn.aestronglyMeasurable.aemeasurable.div hrc.measurable.aemeasurable).aestronglyMeasurable
  -- scalar exterior bound, including the branch `r x = 0` and the level `r x = rho / 2`
  have hext : ∀ x ∈ Bᶜ, ‖n x / r x‖ ≤ (2 / rho) * n x := by
    intro x hx
    have hr0 : 0 ≤ r x := Real.sqrt_nonneg _
    have hn0 : 0 ≤ n x := sq_nonneg _
    have hx' : 0 < r x → rho / 2 ≤ r x := by
      intro h
      by_contra hlt
      exact hx ⟨h, lt_of_not_le hlt⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn0 hr0)]
    rcases hr0.eq_or_lt with h | h
    · rw [← h, div_zero]
      positivity
    · rw [div_le_iff₀ h]
      calc n x = (2 / rho) * n x * (rho / 2) := by field_simp
        _ ≤ (2 / rho) * n x * r x :=
          mul_le_mul_of_nonneg_left (hx' h) (by positivity)
  have hmaj : Integrable (fun x => (2 / rho) * n x) muX := hn.const_mul (2 / rho)
  have hBc : IntegrableOn (fun x => n x / r x) Bᶜ muX :=
    hmaj.integrableOn.mono' hfm.restrict (ae_restrict_of_forall_mem hBm.compl hext)
  have hint : Integrable (fun x => n x / r x) muX := by
    have h := hlocal.union hBc
    rwa [Set.union_compl_self, integrableOn_univ] at h
  -- the actual L² norm identity on this carrier
  have hnorm : ‖g‖ ^ 2 = ∫ x : X3, n x ∂muX := by
    have h2 := MeasureTheory.L2.inner_def (𝕜 := ℂ) g g
    simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h2
    rw [integral_ofReal] at h2
    exact RCLike.ofReal_injective h2
  refine ⟨hint, ?_⟩
  rw [← integral_add_compl hBm hint]
  refine add_le_add_left ?_ _
  calc ∫ x in Bᶜ, n x / r x ∂muX ≤ ∫ x in Bᶜ, (2 / rho) * n x ∂muX :=
        setIntegral_mono_on hBc hmaj.integrableOn hBm.compl
          (fun x hx => (le_abs_self _).trans (hext x hx))
    _ ≤ ∫ x, (2 / rho) * n x ∂muX :=
        setIntegral_le_integral hmaj
          (Filter.Eventually.of_forall fun x => by
            have : 0 ≤ n x := sq_nonneg _
            positivity)
    _ = (2 / rho) * ‖g‖ ^ 2 := by rw [integral_const_mul, hnorm]

end Input2LocalKnotMassGlobal324

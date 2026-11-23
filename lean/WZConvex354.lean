import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
INPUT2/004/L5. All derivatives are real derivatives; integrability uses Lebesgue
volume on the whole real line. No KW/operator premise is imported or assumed.
-/
set_option autoImplicit false
open MeasureTheory Set Filter

namespace WZConvex354

/-- Monotone supplied derivatives give convexity, with no integrability premise. -/
theorem convex_of_monotone_deriv {ψ ψ1 : ℝ → ℝ}
    (hd : ∀ s, HasDerivAt ψ (ψ1 s) s) (hm : Monotone ψ1) :
    ConvexOn ℝ univ ψ := by
  have hc : Continuous ψ := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hmono : MonotoneOn (deriv ψ) (interior (univ : Set ℝ)) := by
    intro x hx y hy hxy
    rw [(hd x).deriv, (hd y).deriv]
    exact hm hxy
  exact hmono.convexOn_of_deriv convex_univ hc.continuousOn
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt)

/-- At every point one closed half-line stays above that point's value.
The endpoint is included explicitly, independently of the strict secant lemmas. -/
theorem halfline_lower_bound {ψ ψ1 : ℝ → ℝ}
    (hd : ∀ s, HasDerivAt ψ (ψ1 s) s) (hc : ConvexOn ℝ univ ψ) (s : ℝ) :
    (∀ t ∈ Ici s, ψ s ≤ ψ t) ∨ (∀ t ∈ Iic s, ψ s ≤ ψ t) := by
  by_cases hp : 0 ≤ ψ1 s
  · left
    intro t ht
    change s ≤ t at ht
    rcases eq_or_lt_of_le ht with heq | hlt
    · simpa [← heq]
    · have hh := hc.le_slope_of_hasDerivAt (mem_univ s) (mem_univ t) hlt (hd s)
      rw [slope_def_field] at hh
      have hh' := (le_div_iff₀ (sub_pos.mpr hlt)).mp hh
      have hh0 : 0 ≤ ψ1 s * (t - s) := mul_nonneg hp (sub_nonneg.mpr hlt.le)
      linarith
  · right
    intro t ht
    change t ≤ s at ht
    rcases eq_or_lt_of_le ht with heq | hlt
    · simpa [heq]
    · have hh := hc.slope_le_of_hasDerivAt (mem_univ t) (mem_univ s) hlt (hd s)
      rw [slope_def_field] at hh
      have hh' := (div_le_iff₀ (sub_pos.mpr hlt)).mp hh
      have hh0 : ψ1 s * (s - t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (sub_nonneg.mpr hlt.le)
      linarith

/-- A nonnegative constant dominated on an infinite-measure set is zero.
This is only a scalar domination fact, not a convexity or uniqueness assumption. -/
theorem eq_zero_of_infinite_measure_lower_bound {ψ : ℝ → ℝ} {S : Set ℝ} {c : ℝ}
    (hS : MeasurableSet S) (hμ : volume S = ⊤) (hc : 0 ≤ c)
    (hi : Integrable ψ) (hb : ∀ t ∈ S, c ≤ ψ t) : c = 0 := by
  have hci : IntegrableOn (fun _ : ℝ => c) S := by
    apply (hi.integrableOn (s := S)).mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem hS] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg hc] using hb t ht
  rcases integrableOn_const.mp hci with hz | hfinite
  · exact hz
  · rw [hμ] at hfinite
    exact False.elim ((lt_irrefl ⊤) hfinite)

/-- Literal frozen target, with unchanged binder order and conclusion. -/
theorem eq_zero_of_monotone_deriv {ψ ψ1 : ℝ → ℝ}
    (hd : ∀ s, HasDerivAt ψ (ψ1 s) s) (hm : Monotone ψ1)
    (h0 : ∀ s, 0 ≤ ψ s) (hi : MeasureTheory.Integrable ψ) : ∀ s, ψ s = 0 := by
  intro s
  have hc := convex_of_monotone_deriv hd hm
  rcases halfline_lower_bound hd hc s with hr | hl
  · exact eq_zero_of_infinite_measure_lower_bound measurableSet_Ici Real.volume_Ici
      (h0 s) hi hr
  · exact eq_zero_of_infinite_measure_lower_bound measurableSet_Iic Real.volume_Iic
      (h0 s) hi hl

end WZConvex354

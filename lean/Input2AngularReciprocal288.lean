import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
set_option autoImplicit false
open scoped ContDiff
namespace Input2AngularReciprocal288

/-- The explicit regulator `r t = smoothTransition (4 t / delta - 1) / t` (Lean's total division,
so `r 0 = 0 / 0 = 0`) is smooth on all of `ℝ`, vanishes on `t ≤ delta / 4` and equals `t⁻¹` on
`t ≥ delta / 2`. Smoothness at `t ≠ 0` is `ContDiffAt.div`; at `t = 0` the numerator is identically
zero on the neighbourhood `t < delta / 4`, so `r` agrees there with the constant `0`. -/
theorem smooth_reciprocal_regulator
    (delta : ℝ) (hdelta : 0 < delta) :
    let r : ℝ → ℝ := fun t => Real.smoothTransition (4 * t / delta - 1) / t
    ContDiff ℝ ∞ r ∧
      (∀ t : ℝ, t ≤ delta / 4 → r t = 0) ∧
      (∀ t : ℝ, delta / 2 ≤ t → r t = t⁻¹) := by
  intro r
  have hzero : ∀ t : ℝ, t ≤ delta / 4 → Real.smoothTransition (4 * t / delta - 1) = 0 := by
    intro t ht
    apply Real.smoothTransition.zero_of_nonpos
    have h1 : 4 * t / delta ≤ 1 := by
      rw [div_le_one hdelta]
      linarith
    linarith
  have hone : ∀ t : ℝ, delta / 2 ≤ t → Real.smoothTransition (4 * t / delta - 1) = 1 := by
    intro t ht
    apply Real.smoothTransition.one_of_one_le
    have h1 : 2 ≤ 4 * t / delta := by
      rw [le_div_iff₀ hdelta]
      linarith
    linarith
  have haff : ContDiff ℝ ∞ (fun t : ℝ => 4 * t / delta - 1) :=
    ((contDiff_const.mul contDiff_id).div_const delta).sub contDiff_const
  have hnum : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (4 * t / delta - 1)) :=
    Real.smoothTransition.contDiff.comp haff
  refine ⟨?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have hnhds : Set.Iio (delta / 4) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by positivity)
      have hev : r =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
        filter_upwards [hnhds] with t ht
        show Real.smoothTransition (4 * t / delta - 1) / t = 0
        rw [hzero t (le_of_lt ht), zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact hnum.contDiffAt.div contDiffAt_id hx
  · intro t ht
    show Real.smoothTransition (4 * t / delta - 1) / t = 0
    rw [hzero t ht, zero_div]
  · intro t ht
    show Real.smoothTransition (4 * t / delta - 1) / t = t⁻¹
    rw [hone t ht, one_div]

end Input2AngularReciprocal288

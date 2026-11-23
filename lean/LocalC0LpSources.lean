import PointPickingGeometry
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Restricted Lp data become global sources only through an indicator.
The input field has no all-space integrability or regularity requirement.
These statements apply in particular to the actual finite exponents 4 and 6. -/
set_option autoImplicit false
noncomputable section
namespace KWLocalC0LpSources
open KWTargetPerturbation MeasureTheory Set
open scoped ENNReal

theorem restricted_indicator (Omega : Set Point) (hOmega : MeasurableSet Omega)
    (q : ℝ≥0∞) (f : Point→ℝ) (hf : MemLp f q (volume.restrict Omega)) :
    MemLp (Omega.indicator f) q volume ∧
      eLpNorm (Omega.indicator f) q volume=eLpNorm f q (volume.restrict Omega) := by
  exact ⟨(memLp_indicator_iff_restrict hOmega).mpr hf,
    eLpNorm_indicator_eq_eLpNorm_restrict hOmega⟩

theorem restricted_indicator_mul (Omega : Set Point) (hOmega : MeasurableSet Omega)
    (q : ℝ≥0∞) (f : Point→ℝ) (hf : MemLp f q (volume.restrict Omega))
    (b : Point→ℝ) (hb : AEStronglyMeasurable b volume)
    (B : ℝ) (hB : 0≤B) (hbound : ∀x∈Omega,|b x|≤B) :
    MemLp (fun x=>b x*Omega.indicator f x) q volume ∧
      (eLpNorm (fun x=>b x*Omega.indicator f x) q volume).toReal≤
        B*(eLpNorm f q (volume.restrict Omega)).toReal := by
  obtain ⟨hi,heq⟩ := restricted_indicator Omega hOmega q f hf
  have hnorm : ∀x : Point,‖b x*Omega.indicator f x‖≤B*‖Omega.indicator f x‖ := by
    intro x
    by_cases hx : x∈Omega
    · simp only [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound x hx) (abs_nonneg _)
    · simp [Set.indicator_of_not_mem hx]
  have hg : MemLp (fun x=>b x*Omega.indicator f x) q volume :=
    hi.of_le_mul (hb.mul hi.aestronglyMeasurable) (Filter.Eventually.of_forall hnorm)
  have he : eLpNorm (fun x=>b x*Omega.indicator f x) q volume≤
      ENNReal.ofReal B*eLpNorm f q (volume.restrict Omega) := by
    rw [←heq]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Filter.Eventually.of_forall hnorm) q
  have hfinite : ENNReal.ofReal B*eLpNorm f q (volume.restrict Omega)≠⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne
  have ht := ENNReal.toReal_mono hfinite he
  refine ⟨hg,?_⟩
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB] using ht

end KWLocalC0LpSources

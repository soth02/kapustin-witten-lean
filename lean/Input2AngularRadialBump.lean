import Input2AngularRadialTests
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
open Set MeasureTheory Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

theorem radial_bump (ρ : ℝ) (hρ : 0<ρ) :
    ∃ φ : ℝ→ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆Ioo 0 ρ ∧
      Integrable (fun R=>‖deriv φ R‖^2) ∧ Integrable (fun R=>‖φ R/(R:ℂ)‖^2) ∧
      0 < ∫ R:ℝ, ‖φ R/(R:ℂ)‖^2 := by
  let b : ContDiffBump (ρ/2) := ⟨ρ/8,ρ/4,by positivity,by linarith⟩
  have hs : tsupport (b:ℝ→ℝ) ⊆ Ioo 0 ρ := by
    rw [b.tsupport_eq]
    intro x hx
    have h : |x-ρ/2|≤ρ/4 := Metric.mem_closedBall.mp hx
    exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩
  let φ : ℝ→ℂ := fun R => (R:ℂ)*(b R:ℂ)
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.mul (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hsub : tsupport φ⊆tsupport (b:ℝ→ℝ) := by
    apply closure_mono
    intro x hx h0
    exact hx (by simp [φ,h0])
  have hφc : HasCompactSupport φ := b.hasCompactSupport.of_isClosed_subset isClosed_closure hsub
  have he (R : ℝ) : φ R/(R:ℂ)=(b R:ℂ) := by
    by_cases h0 : R=0
    · subst R
      have hb : b 0 = 0 := Function.nmem_support.mp fun h=> (lt_irrefl 0) (hs (subset_tsupport _ h)).1
      simp [φ,hb]
    · exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr h0)
  have hf : Continuous (fun R:ℝ=>‖(b R:ℂ)‖^2) := (Complex.continuous_ofReal.comp b.continuous).norm.pow 2
  have hst : Function.support (fun R:ℝ=>‖(b R:ℂ)‖^2)=Function.support (b:ℝ→ℝ) := by
    ext x
    simp only [Function.mem_support,ne_eq,pow_eq_zero_iff (by decide : 2≠0),norm_eq_zero,Complex.ofReal_eq_zero]
  have hi : Integrable (fun R:ℝ=>‖(b R:ℂ)‖^2) := hf.integrable_of_hasCompactSupport (by
    change IsCompact (closure _);rw [hst];exact b.hasCompactSupport)
  refine ⟨φ,hφ,hφc,hsub.trans hs,?_,?_,?_⟩
  · apply ((hφ.continuous_deriv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
    apply hφc.deriv.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx h0
    exact hx (by simp [h0])
  · simpa only [he] using hi
  · simp_rw [he]
    rw [integral_pos_iff_support_of_nonneg (fun _=>sq_nonneg _) hi,hst,b.support_eq]
    exact Metric.measure_ball_pos volume _ b.rOut_pos

end Input2AngularGraph

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

open MeasureTheory

namespace Input2Green412

theorem green_integrated {a c : ℝ} (g D : ℝ → ℂ)
    (hg : ∀ t ∈ Set.Ioo a c, HasDerivAt g (-D t) t)
    (hD : ContinuousOn D (Set.Ioo a c))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Set.Ioo a c) :
    ∫ t, ((χ t : ℝ) : ℂ) * D t = ∫ t, ((deriv χ t : ℝ) : ℂ) * g t := by
  -- Proof: `F = χ g` has derivative `χ' g - χ D` at every real point (product rule on `Ioo a c`;
  -- locally zero off `tsupport χ`), and `F`, `χ' g`, `χ D` are continuous with compact support,
  -- so `integral_eq_zero_of_hasDerivAt_of_integrable` (IntegralEqImproper.lean:1009) gives
  -- `∫ (χ' g - χ D) = 0`.
  have hχcont : Continuous χ := hχ.continuous
  have hχ'cont : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hχdiff : Differentiable ℝ χ := hχ.differentiable le_rfl
  -- supports of the three products lie in `tsupport χ`
  have hs1 : Function.support (fun t => ((χ t : ℝ) : ℂ) * D t) ⊆ tsupport χ := by
    intro t ht
    apply subset_closure
    intro h0
    exact ht (by simp [h0])
  have hs2 : Function.support (fun t => ((deriv χ t : ℝ) : ℂ) * g t) ⊆ tsupport χ := by
    intro t ht
    apply support_deriv_subset
    intro h0
    exact ht (by simp [h0])
  have hsF : Function.support (fun t => ((χ t : ℝ) : ℂ) * g t) ⊆ tsupport χ := by
    intro t ht
    apply subset_closure
    intro h0
    exact ht (by simp [h0])
  have hts1 : tsupport (fun t => ((χ t : ℝ) : ℂ) * D t) ⊆ Set.Ioo a c :=
    (closure_minimal hs1 (isClosed_tsupport χ)).trans hχs
  have hts2 : tsupport (fun t => ((deriv χ t : ℝ) : ℂ) * g t) ⊆ Set.Ioo a c :=
    (closure_minimal hs2 (isClosed_tsupport χ)).trans hχs
  -- continuity
  have hc1 : Continuous (fun t => ((χ t : ℝ) : ℂ) * D t) :=
    ((Complex.continuous_ofReal.comp hχcont).continuousOn.mul hD).continuous_of_tsupport_subset
      isOpen_Ioo hts1
  have hc2 : Continuous (fun t => ((deriv χ t : ℝ) : ℂ) * g t) :=
    ((Complex.continuous_ofReal.comp hχ'cont).continuousOn.mul
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)).continuous_of_tsupport_subset
      isOpen_Ioo hts2
  -- integrability
  have hi1 : Integrable (fun t => ((χ t : ℝ) : ℂ) * D t) :=
    hc1.integrable_of_hasCompactSupport (hχc.mono' hs1)
  have hi2 : Integrable (fun t => ((deriv χ t : ℝ) : ℂ) * g t) :=
    hc2.integrable_of_hasCompactSupport (hχc.mono' hs2)
  -- the global derivative of `F = χ g`
  have hderiv : ∀ t, HasDerivAt (fun t => ((χ t : ℝ) : ℂ) * g t)
      (((deriv χ t : ℝ) : ℂ) * g t - ((χ t : ℝ) : ℂ) * D t) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo a c
    · have h := ((hχdiff t).hasDerivAt.ofReal_comp).mul (hg t ht)
      convert h using 1
      ring
    · have ht' : t ∉ tsupport χ := fun h => ht (hχs h)
      have hev : χ =ᶠ[nhds t] 0 := not_mem_tsupport_iff_eventuallyEq.mp ht'
      have hF0 : (fun t => ((χ t : ℝ) : ℂ) * g t) =ᶠ[nhds t] fun _ => (0 : ℂ) :=
        hev.mono fun s hs => by simp only [Pi.zero_apply] at hs; simp [hs]
      have hχt : χ t = 0 := hev.eq_of_nhds
      have hdχt : deriv χ t = 0 :=
        Function.nmem_support.mp fun h => ht' (support_deriv_subset h)
      have hval : ((deriv χ t : ℝ) : ℂ) * g t - ((χ t : ℝ) : ℂ) * D t = 0 := by
        simp [hχt, hdχt]
      rw [hval]
      exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hF0
  have hcF : Continuous (fun t => ((χ t : ℝ) : ℂ) * g t) :=
    continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  have hiF : Integrable (fun t => ((χ t : ℝ) : ℂ) * g t) :=
    hcF.integrable_of_hasCompactSupport (hχc.mono' hsF)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hi2.sub hi1) hiF
  rw [integral_sub hi2 hi1] at h0
  exact (sub_eq_zero.mp h0).symm

end Input2Green412

import KerRealKappaLocalIntegrability943
import KerRealNewtonianLocalIntegrability942
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace KerRealFirstTestIntegrability945
abbrev Z := KerRealE1SymbolBridge924.Z

/-- The literal update-line derivative is evaluation on the coordinate vector. -/
theorem coordDeriv_eq_fderiv (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (t : Z) (j : Fin 3) :
    KerRealE1SymbolBridge924.coordDeriv phi t j =
      fderiv ℝ phi t (Pi.single j 1) := by
  have hf := (hphi.differentiable (by simp) t).hasFDerivAt
  have h : HasDerivAt (fun s : ℝ => phi (Function.update t j s))
      (fderiv ℝ phi t (Pi.single j 1)) (t j) :=
    hf.comp_hasDerivAt_of_eq (t j) (hasDerivAt_update t j (t j)) (by simp)
  exact h.deriv

theorem coordDeriv_continuous (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (j : Fin 3) :
    Continuous (fun t => KerRealE1SymbolBridge924.coordDeriv phi t j) := by
  simp_rw [coordDeriv_eq_fderiv phi hphi]
  exact (hphi.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const

theorem coordDeriv_zero_off_tsupport (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (j : Fin 3)
    (t : Z) (ht : t ∉ tsupport phi) :
    KerRealE1SymbolBridge924.coordDeriv phi t j = 0 := by
  rw [coordDeriv_eq_fderiv phi hphi, fderiv_of_not_mem_tsupport ℝ ht]
  rfl

theorem first_products_measurable (j : Fin 3) (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) :
    Measurable (fun t => KerRealPuncturedKernel933.kappa t j * phi t) ∧
    Measurable (fun t => KerRealPuncturedKernel933.newtonian t *
      KerRealE1SymbolBridge924.coordDeriv phi t j) :=
  ⟨(KerRealKappaLocalIntegrability943.kappa_measurable j).mul hphi.continuous.measurable,
    KerRealNewtonianLocalIntegrability942.newtonian_measurable.mul
      (coordDeriv_continuous phi hphi j).measurable⟩

/-- Both ordinary convergence clauses of accepted940 N3I, including the origin. -/
theorem newtonian_first_test_integrable
    (j : Fin 3) (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (hc : HasCompactSupport phi) :
    Integrable (fun t : Z => KerRealPuncturedKernel933.kappa t j * phi t)
      (volume : Measure Z) ∧
    Integrable (fun t : Z => KerRealPuncturedKernel933.newtonian t *
      KerRealE1SymbolBridge924.coordDeriv phi t j) (volume : Measure Z) := by
  have hk := KerRealKappaLocalIntegrability943.kappa_integrableOn_compact
    (tsupport phi) hc j
  have hn := KerRealNewtonianLocalIntegrability942.newtonian_integrableOn_compact
    (tsupport phi) hc
  constructor
  · apply (integrableOn_iff_integrable_of_support_subset (s := tsupport phi) ?_).mp
      (hk.mul_continuousOn hphi.continuous.continuousOn hc)
    intro t ht
    by_contra h
    have hz : phi t = 0 := by
      by_contra hp
      exact h (subset_tsupport phi hp)
    exact ht (by simp only [hz, mul_zero])
  · apply (integrableOn_iff_integrable_of_support_subset (s := tsupport phi) ?_).mp
      (hn.mul_continuousOn (coordDeriv_continuous phi hphi j).continuousOn hc)
    intro t ht
    by_contra h
    exact ht (by
      change KerRealPuncturedKernel933.newtonian t *
        KerRealE1SymbolBridge924.coordDeriv phi t j = 0
      rw [coordDeriv_zero_off_tsupport phi hphi j t h, mul_zero])

end KerRealFirstTestIntegrability945

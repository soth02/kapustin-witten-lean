import WeakAdj363
import MollifyDeriv357
import Energy355
import WZConvex354
import MollifyL2
import FLConv
import AdjointEq354

set_option autoImplicit false
open MeasureTheory
open scoped LinearPMap ContDiff

namespace Input2WeakSolutionZero024

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The exact L8 event. Real time and kernels, complex first-slot pairing,
whole-line Lebesgue volume, and equality only almost everywhere. -/
theorem weak_solution_eq_zero_of_adjoint_symm {T : E →ₗ.[ℂ] E}
    (hT : Dense (T.domain : Set E))
    (hsym : ∀ x y : T†.domain,
      @Inner.inner ℂ E _ (T† x) (y : E) = @Inner.inner ℂ E _ (x : E) (T† y))
    {G : ℝ → E} (hGm : MeasureTheory.AEStronglyMeasurable G MeasureTheory.volume)
    (hG2 : MeasureTheory.Integrable (fun t => ‖G t‖ ^ 2))
    (hweak : ∀ v : T.domain, ∀ φ : ℝ → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ t, @Inner.inner ℂ E _ (G t)
        (((deriv φ t : ℝ) : ℂ) • (v : E) + ((φ t : ℝ) : ℂ) • T v) = 0) :
    ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), G t = 0 := by
  have hloc : LocallyIntegrable G :=
    (WZMollifyL2.mollify_sq_integrable
      (κ := fun _ : ℝ => (0 : ℝ)) continuous_const HasCompactSupport.zero hGm hG2).1
  apply ae_eq_zero_of_mollify_eq_zero hloc
  intro κ hκ hκc
  have hκ1 : ContDiff ℝ ∞ (deriv κ) := (contDiff_infty_iff_deriv.mp hκ).2
  have hκ1c : HasCompactSupport (deriv κ) := hκc.deriv
  let Γ : ℝ → E := fun s => ∫ t, κ (s - t) • G t
  let Γ1 : ℝ → E := fun s => ∫ t, deriv κ (s - t) • G t
  let Γ2 : ℝ → E := fun s => ∫ t, deriv (deriv κ) (s - t) • G t
  have h1 : ∀ s, HasDerivAt Γ (Γ1 s) s :=
    fun s => WZMollifyDeriv357.hasDerivAt_mollify hκ hκc hloc s
  have h2 : ∀ s, HasDerivAt Γ1 (Γ2 s) s :=
    fun s => WZMollifyDeriv357.hasDerivAt_mollify hκ1 hκ1c hloc s
  have hgraph : ∀ s, ∃ x y : T†.domain,
      (x : E) = Γ s ∧ (y : E) = Γ1 s ∧ T† x = Γ1 s ∧ T† y = Γ2 s := by
    intro s
    obtain ⟨x, hx, hAx⟩ := WeakAdj363.mollify_mem_adjoint hT hloc hweak hκ hκc s
    obtain ⟨y, hy, hAy⟩ := WeakAdj363.mollify_mem_adjoint hT hloc hweak hκ1 hκ1c s
    exact ⟨x, y, hx, hy, hAx, hAy⟩
  have hen := WZEnergy355.energy_deriv hsym h1 h2 hgraph
  have hm : Monotone (fun s => 2 * RCLike.re (@Inner.inner ℂ E _ (Γ s) (Γ1 s))) :=
    monotone_of_hasDerivAt_nonneg (fun s => (hen s).2)
      (fun s => mul_nonneg (by norm_num) (sq_nonneg _))
  have hz : ∀ s, ‖Γ s‖ ^ 2 = 0 :=
    WZConvex354.eq_zero_of_monotone_deriv (fun s => (hen s).1) hm
      (fun s => sq_nonneg _) (WZMollifyL2.mollify_sq_integrable hκ.continuous hκc hGm hG2).2
  intro s
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hz s))

/-- The exact fixed-operator extension corollary; the imported adjoint equality
supplies symmetry rather than adding it as another hypothesis. -/
theorem weak_solution_eq_zero {T H : E →ₗ.[ℂ] E}
    (hT : Dense (T.domain : Set E)) (hTH : T ≤ H) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = T†.domain)
    {G : ℝ → E} (hGm : MeasureTheory.AEStronglyMeasurable G MeasureTheory.volume)
    (hG2 : MeasureTheory.Integrable (fun t => ‖G t‖ ^ 2))
    (hweak : ∀ v : T.domain, ∀ φ : ℝ → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ t, @Inner.inner ℂ E _ (G t)
        (((deriv φ t : ℝ) : ℂ) • (v : E) + ((φ t : ℝ) : ℂ) • T v) = 0) :
    ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), G t = 0 := by
  exact weak_solution_eq_zero_of_adjoint_symm hT
    (KWWZAdjEq354.adjoint_eq_of_binders hT hTH hSA hdom).2 hGm hG2 hweak

end Input2WeakSolutionZero024

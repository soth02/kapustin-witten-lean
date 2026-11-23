import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Support

set_option autoImplicit false
open MeasureTheory
open scoped LinearPMap ContDiff InnerProductSpace ComplexConjugate

namespace WeakAdj363

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem integral_inner_first {f : ℝ → E} (hf : Integrable f) (v : E) :
    (∫ t, ⟪f t, v⟫_ℂ) = ⟪(∫ t, f t), v⟫_ℂ := by
  calc
    (∫ t, ⟪f t, v⟫_ℂ) = ∫ t, conj (⟪v, f t⟫_ℂ) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => (inner_conj_symm _ _).symm
    _ = conj (∫ t, ⟪v, f t⟫_ℂ) := integral_conj
    _ = ⟪(∫ t, f t), v⟫_ℂ := by rw [integral_inner hf]; exact inner_conj_symm _ _

theorem mollify_mem_adjoint {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E))
    {G : ℝ → E} (hG : MeasureTheory.LocallyIntegrable G)
    (hweak : ∀ v : T.domain, ∀ φ : ℝ → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ t, @Inner.inner ℂ E _ (G t)
        (((deriv φ t : ℝ) : ℂ) • (v : E) + ((φ t : ℝ) : ℂ) • T v) = 0)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (s : ℝ) :
    ∃ x : T†.domain, (x : E) = (∫ t, κ (s - t) • G t) ∧
      T† x = ∫ t, deriv κ (s - t) • G t := by
  have hφ : ContDiff ℝ ∞ (fun t => κ (s - t)) :=
    hκ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport (fun t => κ (s - t)) :=
    hκc.comp_homeomorph (Homeomorph.subLeft s)
  have hdc : HasCompactSupport (fun t => deriv κ (s - t)) :=
    hκc.deriv.comp_homeomorph (Homeomorph.subLeft s)
  have hd : Continuous (deriv κ) := hκ.continuous_deriv (by simp)
  have hI : Integrable (fun t => κ (s - t) • G t) :=
    hG.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  have hJ : Integrable (fun t => deriv κ (s - t) • G t) :=
    hG.integrable_smul_left_of_hasCompactSupport
      (hd.comp (continuous_const.sub continuous_id)) hdc
  have hderiv (t : ℝ) : deriv (fun u => κ (s - u)) t = -deriv κ (s - t) := by
    have hk : HasDerivAt κ (deriv κ (s - t)) (s - t) :=
      ((hκ.differentiable (by simp)) (s - t)).hasDerivAt
    simpa only [Function.comp_def, mul_neg_one] using
      (hk.comp t ((hasDerivAt_id t).const_sub s)).deriv
  have hpair : ∀ v : T.domain,
      ⟪(∫ t, deriv κ (s - t) • G t), (v : E)⟫_ℂ =
        ⟪(∫ t, κ (s - t) • G t), T v⟫_ℂ := by
    intro v
    have hp (t : ℝ) :
        ⟪G t, ((deriv (fun u => κ (s - u)) t : ℝ) : ℂ) • (v : E) +
          ((κ (s - t) : ℝ) : ℂ) • T v⟫_ℂ =
        ⟪κ (s - t) • G t, T v⟫_ℂ -
          ⟪deriv κ (s - t) • G t, (v : E)⟫_ℂ := by
      simp only [hderiv, inner_add_right, inner_smul_right, Complex.ofReal_neg,
        neg_mul, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
        RCLike.conj_ofReal]
      ring_nf
      rw [mul_comm (↑(deriv κ (s - t)) : ℂ), mul_comm (↑(κ (s - t)) : ℂ)]
      rfl
    have hz : (∫ t, ⟪κ (s - t) • G t, T v⟫_ℂ -
        ⟪deriv κ (s - t) • G t, (v : E)⟫_ℂ) = 0 :=
      (integral_congr_ae (Filter.Eventually.of_forall hp)).symm.trans
        (hweak v _ hφ hφc)
    rw [integral_sub (hI.inner_const (𝕜 := ℂ) (T v))
      (hJ.inner_const (𝕜 := ℂ) (v : E)),
      integral_inner_first hI, integral_inner_first hJ] at hz
    exact (sub_eq_zero.mp hz).symm
  have hm : (∫ t, κ (s - t) • G t) ∈ T†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists _ ⟨_, hpair⟩
  refine ⟨⟨_, hm⟩, rfl, ?_⟩
  exact LinearPMap.adjoint_apply_eq hT _ hpair

end WeakAdj363

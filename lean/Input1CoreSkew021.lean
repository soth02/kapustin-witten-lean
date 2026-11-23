import CoreDifferential717
import Mathlib.Analysis.InnerProductSpace.Calculus
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set KWKerRealSourceBindCore717
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1CoreSkew021
theorem diagonalAd_skew (a : Space) (v w : V) :
    ⟪diagonalAd a v, w⟫_ℝ + ⟪v, diagonalAd a w⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  simp [diagonalAd, taubesBracket, Fin.sum_univ_succ]
  <;> ring
end Input1CoreSkew021

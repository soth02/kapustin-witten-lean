import PairVector1431
import WeakLinearODE1445

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Input2ProfileWeak456

theorem test_deriv_support {ξ : ℝ → ℝ} : tsupport (deriv ξ) ⊆ tsupport ξ :=
  closure_minimal (by
    intro x hx
    by_contra hn
    exact (Function.mem_support.mp hx)
      ((not_mem_tsupport_iff_eventuallyEq.mp hn).deriv_eq.trans (deriv_const x 0)))
    (isClosed_tsupport ξ)

theorem transpose_point {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A B D : F →L[ℝ] F)
    (hA : ∀ x y, ⟪A x, y⟫_ℂ = -⟪x, A y⟫_ℂ)
    (hD : ∀ x y, ⟪D x, y⟫_ℂ = -⟪x, D y⟫_ℂ)
    (hB : ∀ x y, ⟪B x, y⟫_ℂ - ⟪x, B y⟫_ℂ = ⟪D x, y⟫_ℂ)
    (r s : ℝ) (φ z : F) :
    ⟪r • A φ + s • B φ, z⟫_ℂ =
      ⟪φ, -(r • A z) + s • B z - s • D z⟫_ℂ := by
  have hb := hB φ z
  rw [hD] at hb
  simp only [inner_add_left, inner_smul_left_eq_smul, inner_add_right, inner_sub_right,
    inner_neg_right, inner_smul_right_eq_smul, hA, Complex.real_smul]
  linear_combination (s : ℂ) * hb

end Input2ProfileWeak456

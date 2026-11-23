import Mathlib.Analysis.InnerProductSpace.Basic

set_option autoImplicit false

open scoped InnerProductSpace

namespace Input2Polarization454

/-! Complex polarization of the diagonal coefficient identity.

Conventions (pinned Mathlib `Mathlib/Analysis/InnerProductSpace/Basic.lean`):
`inner_smul_left : ⟪r • x, y⟫ = r† * ⟪x, y⟫` (conjugate-linear in the first slot, line 98),
`inner_smul_right : ⟪x, r • y⟫ = r * ⟪x, y⟫` (line 108).

Proof: `S x y := ⟪B x, y⟫ - ⟪x, B y⟫ - ⟪A' x, y⟫` is additive in both slots, conjugate-homogeneous
in the first and homogeneous in the second; `S x x = 0` by `hdiag` and `hAskew x x`;
`S (x + y) (x + y) = 0` gives `S x y + S y x = 0`; `S (I • x + y) (I • x + y) = 0` gives
`-I * S x y + I * S y x = 0`; hence `S x y = 0`. -/

theorem twovector_of_diagonal {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (B A' : F → F)
    (hBadd : ∀ x y : F, B (x + y) = B x + B y)
    (hBsmul : ∀ (c : ℂ) (x : F), B (c • x) = c • B x)
    (hAadd : ∀ x y : F, A' (x + y) = A' x + A' y)
    (hAsmul : ∀ (c : ℂ) (x : F), A' (c • x) = c • A' x)
    (hAskew : ∀ x y : F, ⟪A' x, y⟫_ℂ = -⟪x, A' y⟫_ℂ)
    (hdiag : ∀ x : F, ⟪B x, x⟫_ℂ - ⟪x, B x⟫_ℂ = -⟪x, A' x⟫_ℂ) :
    ∀ x y : F, ⟪B x, y⟫_ℂ - ⟪x, B y⟫_ℂ = ⟪A' x, y⟫_ℂ := by
  obtain ⟨S, hS⟩ : ∃ S : F → F → ℂ,
      ∀ x y : F, S x y = ⟪B x, y⟫_ℂ - ⟪x, B y⟫_ℂ - ⟪A' x, y⟫_ℂ := ⟨_, fun _ _ => rfl⟩
  have hS0 : ∀ x : F, S x x = 0 := by
    intro x
    rw [hS, hdiag x, hAskew x x]
    ring
  have haddL : ∀ x y z : F, S (x + y) z = S x z + S y z := by
    intro x y z
    simp only [hS, hBadd, hAadd, inner_add_left, inner_add_right]
    ring
  have haddR : ∀ x y z : F, S x (y + z) = S x y + S x z := by
    intro x y z
    simp only [hS, hBadd, inner_add_left, inner_add_right]
    ring
  have hsmulL : ∀ (c : ℂ) (x y : F), S (c • x) y = (starRingEnd ℂ) c * S x y := by
    intro c x y
    simp only [hS, hBsmul, hAsmul, inner_smul_left]
    ring
  have hsmulR : ∀ (c : ℂ) (x y : F), S x (c • y) = c * S x y := by
    intro c x y
    simp only [hS, hBsmul, inner_smul_right]
    ring
  intro x y
  have h1 : S x y + S y x = 0 := by
    have h := hS0 (x + y)
    simp only [haddL, haddR, hS0] at h
    linear_combination h
  have h2 : -Complex.I * S x y + Complex.I * S y x = 0 := by
    have h := hS0 (Complex.I • x + y)
    simp only [haddL, haddR, hsmulL, hsmulR, hS0, Complex.conj_I] at h
    linear_combination h
  have h3 : S x y = 0 := by
    linear_combination (1 / 2 : ℂ) * h1 + (Complex.I / 2) * h2
      - ((S y x - S x y) / 2) * Complex.I_sq
  rw [hS] at h3
  linear_combination h3

end Input2Polarization454

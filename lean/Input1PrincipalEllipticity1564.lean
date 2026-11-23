import TransposeTest1562
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open RegularDistribution1545
open TransposeTest1562
open scoped BigOperators
namespace Input1PrincipalEllipticity1564

noncomputable def Symbol (a : Coefficients) (x ξ : E) : Matrix I I ℂ :=
  -((ξ 0 : ℂ)^2) • a 3 x - ((ξ 0 : ℂ) * (ξ 1 : ℂ)) • a 4 x
    - ((ξ 1 : ℂ)^2) • a 5 x

noncomputable def Elliptic (a : Coefficients) : Prop :=
  ∀ x ∈ B, ∀ ξ : E, ξ ≠ 0 →
    ∃ r : Matrix I I ℂ, Symbol a x ξ * r = 1 ∧ r * Symbol a x ξ = 1

-- Entrywise real-to-complex casts, exactly as in actualCoeff.
noncomputable def principalFamily (lower : Fin 3 → E → Matrix I I ℂ) : Coefficients :=
  ![lower 0, lower 1, lower 2,
    (fun x i j => ((-(1-x 0^2) * (1 : Matrix I I ℝ) i j : ℝ) : ℂ)),
    (fun x i j => (((2*x 0*x 1) * (1 : Matrix I I ℝ) i j : ℝ) : ℂ)),
    (fun x i j => ((-(1-x 1^2) * (1 : Matrix I I ℝ) i j : ℝ) : ℂ))]

noncomputable def scalar (x ξ : E) : ℝ :=
  ξ 0^2 + ξ 1^2 - (x 0*ξ 0+x 1*ξ 1)^2

theorem symbol_identity (lower : Fin 3 → E → Matrix I I ℂ) (x ξ : E) :
    Symbol (principalFamily lower) x ξ = (scalar x ξ : ℂ) • (1 : Matrix I I ℂ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Symbol, principalFamily, scalar, Matrix.one_apply, Matrix.smul_apply]
    ring
  · simp [Symbol, principalFamily, scalar, Matrix.one_apply, Matrix.smul_apply, h]

theorem norm_square (x : E) : ‖x‖^2 = x 0^2 + x 1^2 := by
  simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
    (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) x)

theorem scalar_pos (x ξ : E) (hx : x ∈ B) (hξ : ξ ≠ 0) : 0 < scalar x ξ := by
  have hn : ‖x‖ < 1 := hx
  have hd : x 0^2 + x 1^2 < 1 := by
    rw [← norm_square]
    nlinarith [norm_nonneg x]
  have hp : 0 < ξ 0^2 + ξ 1^2 := by
    rw [← norm_square]
    exact sq_pos_of_pos (norm_pos_iff.mpr hξ)
  have hc : (x 0*ξ 0+x 1*ξ 1)^2 ≤
      (x 0^2+x 1^2)*(ξ 0^2+ξ 1^2) := by
    nlinarith [sq_nonneg (x 0*ξ 1-x 1*ξ 0)]
  have hm := mul_pos (sub_pos.mpr hd) hp
  dsimp [scalar]
  nlinarith

theorem inverse_products (lower : Fin 3 → E → Matrix I I ℂ) (x ξ : E)
    (hs : scalar x ξ ≠ 0) :
    Symbol (principalFamily lower) x ξ * ((scalar x ξ : ℂ)⁻¹ • (1 : Matrix I I ℂ)) = 1 ∧
    ((scalar x ξ : ℂ)⁻¹ • (1 : Matrix I I ℂ)) * Symbol (principalFamily lower) x ξ = 1 := by
  have hz : (scalar x ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  rw [symbol_identity]
  constructor <;> simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    smul_smul, mul_inv_cancel₀ hz, inv_mul_cancel₀ hz, one_smul]

theorem principal_elliptic (lower : Fin 3 → E → Matrix I I ℂ) :
    Elliptic (principalFamily lower) := by
  intro x hx ξ hξ
  exact ⟨(scalar x ξ : ℂ)⁻¹ • (1 : Matrix I I ℂ),
    inverse_products lower x ξ (ne_of_gt (scalar_pos x ξ hx hξ))⟩
end Input1PrincipalEllipticity1564

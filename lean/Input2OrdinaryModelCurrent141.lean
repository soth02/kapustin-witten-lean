import Input2OrdinaryModelPolynomial141
set_option autoImplicit false
open KWSzaHtail258 KWStaticKWAlgebra
open scoped InnerProductSpace
namespace Input2OrdinaryModelCurrent141

open Input2OrdinaryModelPolynomial141

/-! Cubic normal-current multiplier `beta = (7/6) • alpha - (1/6) • alpha^3` and its
positive-square bound on the original 24-dimensional complex fibre `CValue`.
Derived by polynomial algebra and actual fibre linearity from the accepted
`Input2OrdinaryModelPolynomial141` (`alpha_herm`, `alpha_quartic`, `G2_sq`, `alpha_G2`,
`ordinary_model_polynomial`) and `KWPairPrincipal314.principal_skew` (328). -/

/-- The skeleton's cubic multiplier `beta = (7/6) • alpha - (1/6) • alpha^3`. -/
noncomputable def betaC (z : CValue) : CValue :=
  ((7 : ℂ) / 6) • alphaC z -
    ((1 : ℂ) / 6) • alphaC (alphaC (alphaC z))

/-- The auxiliary operator `Q z = alpha (alpha z) - z`. -/
noncomputable def QC (z : CValue) : CValue :=
  alphaC (alphaC z) - z

/-- The skeleton's tangential current `Ctan j z = -(G 2 (G j z))`. -/
noncomputable def CtanC (j : Fin 3) (z : CValue) : CValue :=
  -(KWPairPrincipal314.principal 2 (KWPairPrincipal314.principal j z))

/-! Actual fibre linearity from nondegeneracy of the right inner-product slot. -/

theorem eq_of_inner_right {u v : CValue} (h : ∀ w : CValue, ⟪w, u⟫_ℂ = ⟪w, v⟫_ℂ) : u = v := by
  have h0 : ⟪u - v, u - v⟫_ℂ = 0 := by
    rw [inner_sub_right, h (u - v), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

theorem adj_add {T Tstar : CValue → CValue}
    (hstar : ∀ w z : CValue, ⟪w, T z⟫_ℂ = ⟪Tstar w, z⟫_ℂ) (z₁ z₂ : CValue) :
    T (z₁ + z₂) = T z₁ + T z₂ := by
  apply eq_of_inner_right
  intro w
  rw [hstar w (z₁ + z₂), inner_add_right, ← hstar w z₁, ← hstar w z₂, ← inner_add_right]

theorem adj_smul {T Tstar : CValue → CValue}
    (hstar : ∀ w z : CValue, ⟪w, T z⟫_ℂ = ⟪Tstar w, z⟫_ℂ) (c : ℂ) (z : CValue) :
    T (c • z) = c • T z := by
  apply eq_of_inner_right
  intro w
  rw [hstar w (c • z), inner_smul_right, ← hstar w z, ← inner_smul_right]

theorem adj_neg {T Tstar : CValue → CValue}
    (hstar : ∀ w z : CValue, ⟪w, T z⟫_ℂ = ⟪Tstar w, z⟫_ℂ) (z : CValue) :
    T (-z) = -T z := by
  apply eq_of_inner_right
  intro w
  rw [hstar w (-z), inner_neg_right, ← hstar w z, ← inner_neg_right]

theorem adj_sub {T Tstar : CValue → CValue}
    (hstar : ∀ w z : CValue, ⟪w, T z⟫_ℂ = ⟪Tstar w, z⟫_ℂ) (z₁ z₂ : CValue) :
    T (z₁ - z₂) = T z₁ - T z₂ := by
  apply eq_of_inner_right
  intro w
  rw [hstar w (z₁ - z₂), inner_sub_right, ← hstar w z₁, ← hstar w z₂, ← inner_sub_right]

theorem alpha_star (w z : CValue) : ⟪w, alphaC z⟫_ℂ = ⟪alphaC w, z⟫_ℂ :=
  (alpha_herm w z).symm

theorem alphaC_add (z₁ z₂ : CValue) : alphaC (z₁ + z₂) = alphaC z₁ + alphaC z₂ :=
  adj_add alpha_star z₁ z₂

theorem alphaC_smul (c : ℂ) (z : CValue) : alphaC (c • z) = c • alphaC z :=
  adj_smul alpha_star c z

theorem alphaC_neg (z : CValue) : alphaC (-z) = -alphaC z :=
  adj_neg alpha_star z

theorem alphaC_sub (z₁ z₂ : CValue) : alphaC (z₁ - z₂) = alphaC z₁ - alphaC z₂ :=
  adj_sub alpha_star z₁ z₂

theorem skew_star {T : CValue → CValue} (hskew : ∀ z w : CValue, ⟪T z, w⟫_ℂ = -⟪z, T w⟫_ℂ)
    (w z : CValue) : ⟪w, T z⟫_ℂ = ⟪-T w, z⟫_ℂ := by
  rw [inner_neg_left, hskew w z, neg_neg]

theorem skew_smul {T : CValue → CValue} (hskew : ∀ z w : CValue, ⟪T z, w⟫_ℂ = -⟪z, T w⟫_ℂ)
    (c : ℂ) (z : CValue) : T (c • z) = c • T z :=
  adj_smul (skew_star hskew) c z

theorem skew_sub {T : CValue → CValue} (hskew : ∀ z w : CValue, ⟪T z, w⟫_ℂ = -⟪z, T w⟫_ℂ)
    (z₁ z₂ : CValue) : T (z₁ - z₂) = T z₁ - T z₂ :=
  adj_sub (skew_star hskew) z₁ z₂

/-! First discriminators: `beta (alpha z) = (1/3) • alpha^2 z + (2/3) • z` and `beta (beta z) = z`,
established from `alpha_quartic` (POLY) and fibre linearity before any norm estimate. -/

/-- First discriminator (part 1): `beta (alpha z) = (1/3) • alpha^2 z + (2/3) • z`. -/
theorem beta_alpha (z : CValue) :
    betaC (alphaC z) = ((1 : ℂ) / 3) • alphaC (alphaC z) + ((2 : ℂ) / 3) • z := by
  apply PiLp.ext
  intro rk
  have hq := congrArg (fun v : CValue => v rk) (alpha_quartic z)
  simp only [betaC, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul] at hq ⊢
  linear_combination -((1 : ℂ) / 6) * hq

theorem alpha_beta (z : CValue) :
    alphaC (betaC z) = betaC (alphaC z) := by
  unfold betaC
  rw [alphaC_sub, alphaC_smul, alphaC_smul]

/-- First discriminator (part 2, Conjunct 2): `beta (beta z) = z`. -/
theorem beta_sq (z : CValue) : betaC (betaC z) = z := by
  have h1 : alphaC (betaC z) = ((1 : ℂ) / 3) • alphaC (alphaC z) + ((2 : ℂ) / 3) • z := by
    rw [alpha_beta, beta_alpha]
  have h2 : alphaC (alphaC (betaC z)) =
      ((1 : ℂ) / 3) • alphaC (alphaC (alphaC z)) + ((2 : ℂ) / 3) • alphaC z := by
    rw [h1, alphaC_add, alphaC_smul, alphaC_smul]
  have h3 : alphaC (alphaC (alphaC (betaC z))) =
      ((1 : ℂ) / 3) • alphaC (alphaC (alphaC (alphaC z))) + ((2 : ℂ) / 3) • alphaC (alphaC z) := by
    rw [h2, alphaC_add, alphaC_smul, alphaC_smul]
  change ((7 : ℂ) / 6) • alphaC (betaC z) - ((1 : ℂ) / 6) • alphaC (alphaC (alphaC (betaC z))) = z
  rw [h3, h1]
  apply PiLp.ext
  intro rk
  have hq := congrArg (fun v : CValue => v rk) (alpha_quartic z)
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul] at hq ⊢
  linear_combination -((1 : ℂ) / 18) * hq

/-! Hermiticity, `Q^2 = 3 Q`, positive-square identity, and lower bound. -/

theorem alpha3_herm (z w : CValue) :
    ⟪alphaC (alphaC (alphaC z)), w⟫_ℂ = ⟪z, alphaC (alphaC (alphaC w))⟫_ℂ := by
  rw [alpha_herm, alpha_herm, alpha_herm]

/-- Conjunct 1: `beta` is Hermitian on `CValue`. -/
theorem beta_herm (z w : CValue) : ⟪betaC z, w⟫_ℂ = ⟪z, betaC w⟫_ℂ := by
  unfold betaC
  rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, alpha_herm, alpha3_herm]
  simp only [map_div₀, map_ofNat, map_one]

/-- For `Q = alpha^2 - I`, the quartic gives `Q^2 = 3 Q`. -/
theorem Q_sq (z : CValue) : QC (QC z) = (3 : ℂ) • QC z := by
  have h1 : alphaC (QC z) = alphaC (alphaC (alphaC z)) - alphaC z := by
    unfold QC
    rw [alphaC_sub]
  have h2 : alphaC (alphaC (QC z)) =
      alphaC (alphaC (alphaC (alphaC z))) - alphaC (alphaC z) := by
    rw [h1, alphaC_sub]
  change alphaC (alphaC (QC z)) - QC z = (3 : ℂ) • QC z
  rw [h2]
  unfold QC
  apply PiLp.ext
  intro rk
  have hq := congrArg (fun v : CValue => v rk) (alpha_quartic z)
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul] at hq ⊢
  linear_combination hq

theorem beta_alpha_eq_Q (z : CValue) :
    betaC (alphaC z) = z + ((1 : ℂ) / 9) • QC (QC z) := by
  rw [beta_alpha, Q_sq]
  unfold QC
  apply PiLp.ext
  intro rk
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem Q_herm (z w : CValue) : ⟪QC z, w⟫_ℂ = ⟪z, QC w⟫_ℂ := by
  unfold QC
  rw [inner_sub_left, inner_sub_right, alpha_herm, alpha_herm]

theorem inner_beta_alpha (z : CValue) :
    ⟪betaC (alphaC z), z⟫_ℂ = ⟪z, z⟫_ℂ + (((1 : ℝ) / 9 : ℝ) : ℂ) * ⟪QC z, QC z⟫_ℂ := by
  rw [beta_alpha_eq_Q, inner_add_left, inner_smul_left, Q_herm (QC z) z]
  simp only [map_div₀, map_one, map_ofNat, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]

theorem re_inner_self (x : CValue) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

/-- Conjunct 5: exact positive-square identity for `Re ⟪beta (alpha z), z⟫_ℂ`. -/
theorem beta_alpha_re (z : CValue) :
    (⟪betaC (alphaC z), z⟫_ℂ).re =
      ‖z‖ ^ 2 + ((1 : ℝ) / 9) * ‖alphaC (alphaC z) - z‖ ^ 2 := by
  rw [inner_beta_alpha, Complex.add_re, Complex.re_ofReal_mul, re_inner_self, re_inner_self]
  rfl

/-- Conjunct 6: lower bound `‖z‖ ^ 2 ≤ (⟪beta (alpha z), z⟫_ℂ).re`. -/
theorem beta_alpha_lower (z : CValue) : ‖z‖ ^ 2 ≤ (⟪betaC (alphaC z), z⟫_ℂ).re := by
  rw [beta_alpha_re]
  linarith [sq_nonneg ‖alphaC (alphaC z) - z‖]

/-! Isometry and Hermiticity of `beta ∘ (-G 2)` and `beta ∘ Ctan j`. -/

theorem inner_beta_neg_G2_self (z : CValue) :
    ⟪betaC (-(KWPairPrincipal314.principal 2 z)),
      betaC (-(KWPairPrincipal314.principal 2 z))⟫_ℂ = ⟪z, z⟫_ℂ := by
  rw [beta_herm, beta_sq, inner_neg_left, inner_neg_right, neg_neg,
    KWPairPrincipal314.principal_skew, G2_sq, inner_neg_right, neg_neg]

/-- Conjunct 3: `beta ∘ (-G 2)` is an isometry on `CValue`. -/
theorem beta_neg_G2_norm (z : CValue) :
    ‖betaC (-(KWPairPrincipal314.principal 2 z))‖ = ‖z‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (betaC (-(KWPairPrincipal314.principal 2 z))),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) z, inner_beta_neg_G2_self]

theorem alpha3_anticomm {T : CValue → CValue}
    (hanti : ∀ z : CValue, alphaC (T z) = -T (alphaC z)) (z : CValue) :
    alphaC (alphaC (alphaC (T z))) = -T (alphaC (alphaC (alphaC z))) := by
  calc
    alphaC (alphaC (alphaC (T z))) = alphaC (alphaC (-T (alphaC z))) := by rw [hanti z]
    _ = alphaC (-alphaC (T (alphaC z))) := by rw [alphaC_neg]
    _ = alphaC (-(-T (alphaC (alphaC z)))) := by rw [hanti (alphaC z)]
    _ = alphaC (T (alphaC (alphaC z))) := by rw [neg_neg]
    _ = -T (alphaC (alphaC (alphaC z))) := by rw [hanti (alphaC (alphaC z))]

theorem beta_anticomm {T : CValue → CValue}
    (hskew : ∀ z w : CValue, ⟪T z, w⟫_ℂ = -⟪z, T w⟫_ℂ)
    (hanti : ∀ z : CValue, alphaC (T z) = -T (alphaC z)) (z : CValue) :
    betaC (T z) = -T (betaC z) := by
  unfold betaC
  rw [alpha3_anticomm hanti z, hanti z, skew_sub hskew, skew_smul hskew, skew_smul hskew]
  apply PiLp.ext
  intro rk
  simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem beta_comp_herm_of_skew_anticomm {T : CValue → CValue}
    (hskew : ∀ z w : CValue, ⟪T z, w⟫_ℂ = -⟪z, T w⟫_ℂ)
    (hanti : ∀ z : CValue, alphaC (T z) = -T (alphaC z)) (z w : CValue) :
    ⟪betaC (T z), w⟫_ℂ = ⟪z, betaC (T w)⟫_ℂ := by
  rw [beta_herm, hskew, ← inner_neg_right, ← beta_anticomm hskew hanti w]

theorem neg_G2_skew (z w : CValue) :
    ⟪-(KWPairPrincipal314.principal 2 z), w⟫_ℂ =
      -⟪z, -(KWPairPrincipal314.principal 2 w)⟫_ℂ := by
  rw [inner_neg_left, inner_neg_right, KWPairPrincipal314.principal_skew]

theorem alpha_neg_G2 (z : CValue) :
    alphaC (-(KWPairPrincipal314.principal 2 z)) =
      -(-(KWPairPrincipal314.principal 2 (alphaC z))) := by
  rw [alphaC_neg, alpha_G2]

/-- Conjunct 4: `beta ∘ (-G 2)` is Hermitian on `CValue`. -/
theorem beta_neg_G2_herm (z w : CValue) :
    ⟪betaC (-(KWPairPrincipal314.principal 2 z)), w⟫_ℂ =
      ⟪z, betaC (-(KWPairPrincipal314.principal 2 w))⟫_ℂ :=
  beta_comp_herm_of_skew_anticomm neg_G2_skew alpha_neg_G2 z w

/-- Conjunct 7: `beta ∘ Ctan j` is Hermitian for every tangential `j ≠ 2`. -/
theorem beta_Ctan_herm (j : Fin 3) (hj : j ≠ 2) (z w : CValue) :
    ⟪betaC (CtanC j z), w⟫_ℂ = ⟪z, betaC (CtanC j w)⟫_ℂ := by
  have hpoly := (ordinary_model_polynomial).2.2.2.2 j hj
  exact beta_comp_herm_of_skew_anticomm hpoly.1 hpoly.2 z w

theorem ordinary_model_current :
  let M : CValue → CValue := fun z =>
    Input2OrdinaryPhaseAlgebra139.Cm 0 (staticPhi 1 1 0 ![0, 0, 1]) z
  let G : Fin 3 → CValue → CValue := KWPairPrincipal314.principal
  let alpha : CValue → CValue := fun z => G 2 (M z)
  let beta : CValue → CValue := fun z =>
    ((7 : ℂ) / 6) • alpha z -
      ((1 : ℂ) / 6) • alpha (alpha (alpha z))
  let Ctan : Fin 3 → CValue → CValue := fun j z => -(G 2 (G j z))
  (∀ z w : CValue, ⟪beta z, w⟫_ℂ = ⟪z, beta w⟫_ℂ) ∧
  (∀ z : CValue, beta (beta z) = z) ∧
  (∀ z : CValue, ‖beta (-(G 2 z))‖ = ‖z‖) ∧
  (∀ z w : CValue,
    ⟪beta (-(G 2 z)), w⟫_ℂ = ⟪z, beta (-(G 2 w))⟫_ℂ) ∧
  (∀ z : CValue,
    (⟪beta (alpha z), z⟫_ℂ).re =
      ‖z‖ ^ 2 + ((1 : ℝ) / 9) * ‖alpha (alpha z) - z‖ ^ 2) ∧
  (∀ z : CValue, ‖z‖ ^ 2 ≤ (⟪beta (alpha z), z⟫_ℂ).re) ∧
  (∀ j : Fin 3, j ≠ 2 → ∀ z w : CValue,
    ⟪beta (Ctan j z), w⟫_ℂ = ⟪z, beta (Ctan j w)⟫_ℂ) := by
  intro M G alpha beta Ctan
  exact ⟨beta_herm, beta_sq, beta_neg_G2_norm, beta_neg_G2_herm,
    beta_alpha_re, beta_alpha_lower, beta_Ctan_herm⟩
end Input2OrdinaryModelCurrent141

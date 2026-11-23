import Input2OrdinaryModelCurrent141
import Mathlib.Analysis.InnerProductSpace.Calculus
set_option autoImplicit false
open KWSzaHtail258
open scoped BigOperators InnerProductSpace
namespace Input2OrdinaryCurrentDivergence143

open Input2OrdinaryModelPolynomial141
open Input2OrdinaryModelCurrent141

/-! Pointwise spatial normal-current divergence identity at the literal cubic multiplier `beta`.
Derived from the accepted `Input2OrdinaryModelCurrent141` (`beta_herm`, `beta_Ctan_herm`,
`beta_alpha_re`, `adj_add`, `adj_smul`, `skew_star`, `skew_smul`), the accepted
`Input2OrdinaryModelPolynomial141` (`G2_sq`), `KWPairPrincipal314.principal_skew`, and
`Mathlib.Analysis.InnerProductSpace.Calculus` (`fderiv_inner_apply`). -/

theorem real_smul_cvalue (r : ℝ) (z : CValue) : r • z = (r : ℂ) • z := by
  apply PiLp.ext
  intro rk
  exact Complex.real_smul

theorem beta_star (w z : CValue) : ⟪w, betaC z⟫_ℂ = ⟪betaC w, z⟫_ℂ :=
  (beta_herm w z).symm

theorem betaC_add (z₁ z₂ : CValue) : betaC (z₁ + z₂) = betaC z₁ + betaC z₂ :=
  adj_add beta_star z₁ z₂

theorem betaC_smul (c : ℂ) (z : CValue) : betaC (c • z) = c • betaC z :=
  adj_smul beta_star c z

theorem betaC_real_smul (r : ℝ) (z : CValue) : betaC (r • z) = r • betaC z := by
  rw [real_smul_cvalue, betaC_smul, ← real_smul_cvalue]

theorem G2_add (z₁ z₂ : CValue) :
    KWPairPrincipal314.principal 2 (z₁ + z₂) =
      KWPairPrincipal314.principal 2 z₁ + KWPairPrincipal314.principal 2 z₂ :=
  adj_add (skew_star (KWPairPrincipal314.principal_skew 2)) z₁ z₂

theorem G2_smul (c : ℂ) (z : CValue) :
    KWPairPrincipal314.principal 2 (c • z) = c • KWPairPrincipal314.principal 2 z :=
  skew_smul (KWPairPrincipal314.principal_skew 2) c z

theorem G2_real_smul (r : ℝ) (z : CValue) :
    KWPairPrincipal314.principal 2 (r • z) = r • KWPairPrincipal314.principal 2 z := by
  rw [real_smul_cvalue, G2_smul, ← real_smul_cvalue]

theorem re_inner_herm_comm {T : CValue → CValue}
    (hTh : ∀ z w : CValue, ⟪T z, w⟫_ℂ = ⟪z, T w⟫_ℂ) (z w : CValue) :
    (⟪T z, w⟫_ℂ).re = (⟪T w, z⟫_ℂ).re := by
  rw [hTh z w]
  exact inner_re_symm (𝕜 := ℂ) z (T w)

theorem re_inner_real_smul_left (r : ℝ) (z w : CValue) :
    (⟪r • z, w⟫_ℂ).re = r * (⟪z, w⟫_ℂ).re := by
  rw [real_smul_cvalue, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

theorem fderiv_comp_herm {T : CValue → CValue}
    (hTh : ∀ z w : CValue, ⟪T z, w⟫_ℂ = ⟪z, T w⟫_ℂ)
    (u : (Fin 3 → ℝ) → CValue) (x : Fin 3 → ℝ)
    (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun p : Fin 3 → ℝ => T (u p)) x ∧
      ∀ v : Fin 3 → ℝ, fderiv ℝ (fun p : Fin 3 → ℝ => T (u p)) x v = T (fderiv ℝ u x v) := by
  have hstar : ∀ w z : CValue, ⟪w, T z⟫_ℂ = ⟪T w, z⟫_ℂ := fun w z => (hTh w z).symm
  let L_lm : CValue →ₗ[ℂ] CValue :=
    { toFun := T
      map_add' := adj_add hstar
      map_smul' := fun c z => by simp only [RingHom.id_apply, adj_smul hstar c z] }
  let L : CValue →L[ℝ] CValue := (LinearMap.toContinuousLinearMap L_lm).restrictScalars ℝ
  have hfd : HasFDerivAt (fun p : Fin 3 → ℝ => T (u p)) (L.comp (fderiv ℝ u x)) x :=
    L.hasFDerivAt.comp x hu.hasFDerivAt
  refine ⟨hfd.differentiableAt, fun v => ?_⟩
  rw [hfd.fderiv]
  rfl

theorem fderiv_re_inner_herm {T : CValue → CValue}
    (hTh : ∀ z w : CValue, ⟪T z, w⟫_ℂ = ⟪z, T w⟫_ℂ)
    (u : (Fin 3 → ℝ) → CValue) (x v : Fin 3 → ℝ)
    (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (fun p : Fin 3 → ℝ => (⟪T (u p), u p⟫_ℂ).re) x v =
      2 * (⟪T (fderiv ℝ u x v), u x⟫_ℂ).re := by
  obtain ⟨hTu, hTf⟩ := fderiv_comp_herm hTh u x hu
  have hinner : DifferentiableAt ℝ (fun p : Fin 3 → ℝ => ⟪T (u p), u p⟫_ℂ) x :=
    hTu.inner ℂ hu
  have hre : HasFDerivAt (fun p : Fin 3 → ℝ => (⟪T (u p), u p⟫_ℂ).re)
      (Complex.reCLM.comp (fderiv ℝ (fun p : Fin 3 → ℝ => ⟪T (u p), u p⟫_ℂ) x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hinner.hasFDerivAt
  have h1 : fderiv ℝ (fun p : Fin 3 → ℝ => (⟪T (u p), u p⟫_ℂ).re) x v =
      (fderiv ℝ (fun p : Fin 3 → ℝ => ⟪T (u p), u p⟫_ℂ) x v).re := by
    rw [hre.fderiv]
    rfl
  rw [h1, fderiv_inner_apply ℂ hTu hu v, hTf v, Complex.add_re,
    re_inner_herm_comm hTh (u x) (fderiv ℝ u x v)]
  ring

theorem hn_rearrange (d0 d1 d2 z : CValue) (r : ℝ) :
    d2 + CtanC 0 d0 + CtanC 1 d1 =
      r • alphaC z +
        (-(KWPairPrincipal314.principal 2
          ((KWPairPrincipal314.principal 0 d0 +
            KWPairPrincipal314.principal 1 d1 +
            KWPairPrincipal314.principal 2 d2) +
            r • Input2OrdinaryPhaseAlgebra139.Cm 0
              (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z))) := by
  rw [G2_add, G2_add, G2_add, G2_real_smul, G2_sq d2]
  unfold CtanC alphaC
  apply PiLp.ext
  intro rk
  simp only [PiLp.add_apply, PiLp.neg_apply]
  ring

theorem ordinary_current_divergence
    (u : (Fin 3 → ℝ) → CValue) (x : Fin 3 → ℝ)
    (hu : DifferentiableAt ℝ u x) (hy : 0 < x 2) :
  let G : Fin 3 → CValue → CValue := KWPairPrincipal314.principal
  let M : CValue → CValue := fun z =>
    Input2OrdinaryPhaseAlgebra139.Cm 0
      (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z
  let alpha : CValue → CValue := Input2OrdinaryModelPolynomial141.alphaC
  let beta : CValue → CValue := Input2OrdinaryModelCurrent141.betaC
  let Ctan : Fin 3 → CValue → CValue := Input2OrdinaryModelCurrent141.CtanC
  let HN : ((Fin 3 → ℝ) → CValue) → (Fin 3 → ℝ) → CValue := fun v p =>
    (∑ j : Fin 3, G j (fderiv ℝ v p (Pi.single j 1))) +
      (p 2)⁻¹ • M (v p)
  fderiv ℝ (fun p : Fin 3 → ℝ => (⟪beta (u p), u p⟫_ℂ).re)
      x (Pi.single (2 : Fin 3) 1) +
    (∑ j : Fin 2,
      fderiv ℝ
        (fun p : Fin 3 → ℝ => (⟪beta (Ctan j.castSucc (u p)), u p⟫_ℂ).re)
        x (Pi.single j.castSucc 1)) =
    (2 / x 2) * (‖u x‖ ^ 2 + ((1 : ℝ) / 9) *
      ‖alpha (alpha (u x)) - u x‖ ^ 2) +
    2 * (⟪beta (-(G 2 (HN u x))), u x⟫_ℂ).re := by
  have _ := hy
  intro G M alpha beta Ctan HN
  have h2 : fderiv ℝ (fun p : Fin 3 → ℝ => (⟪beta (u p), u p⟫_ℂ).re)
      x (Pi.single (2 : Fin 3) 1) =
      2 * (⟪betaC (fderiv ℝ u x (Pi.single (2 : Fin 3) 1)), u x⟫_ℂ).re :=
    fderiv_re_inner_herm beta_herm u x (Pi.single (2 : Fin 3) 1) hu
  have h0 : fderiv ℝ (fun p : Fin 3 → ℝ => (⟪beta (Ctan (0 : Fin 2).castSucc (u p)), u p⟫_ℂ).re)
      x (Pi.single (0 : Fin 2).castSucc 1) =
      2 * (⟪betaC (CtanC 0 (fderiv ℝ u x (Pi.single (0 : Fin 3) 1))), u x⟫_ℂ).re :=
    fderiv_re_inner_herm (beta_Ctan_herm 0 (by decide)) u x (Pi.single 0 1) hu
  have h1 : fderiv ℝ (fun p : Fin 3 → ℝ => (⟪beta (Ctan (1 : Fin 2).castSucc (u p)), u p⟫_ℂ).re)
      x (Pi.single (1 : Fin 2).castSucc 1) =
      2 * (⟪betaC (CtanC 1 (fderiv ℝ u x (Pi.single (1 : Fin 3) 1))), u x⟫_ℂ).re :=
    fderiv_re_inner_herm (beta_Ctan_herm 1 (by decide)) u x (Pi.single 1 1) hu
  rw [Fin.sum_univ_two, h2, h0, h1]
  have hHN : HN u x =
      (KWPairPrincipal314.principal 0 (fderiv ℝ u x (Pi.single 0 1)) +
        KWPairPrincipal314.principal 1 (fderiv ℝ u x (Pi.single 1 1)) +
        KWPairPrincipal314.principal 2 (fderiv ℝ u x (Pi.single 2 1))) +
        (x 2)⁻¹ • Input2OrdinaryPhaseAlgebra139.Cm 0
          (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) (u x) := by
    dsimp only [HN, G, M]
    rw [Fin.sum_univ_three]
  have hcomb :
      (⟪betaC (fderiv ℝ u x (Pi.single 2 1)), u x⟫_ℂ).re +
        ((⟪betaC (CtanC 0 (fderiv ℝ u x (Pi.single 0 1))), u x⟫_ℂ).re +
          (⟪betaC (CtanC 1 (fderiv ℝ u x (Pi.single 1 1))), u x⟫_ℂ).re) =
      (⟪betaC (fderiv ℝ u x (Pi.single 2 1) +
        CtanC 0 (fderiv ℝ u x (Pi.single 0 1)) +
        CtanC 1 (fderiv ℝ u x (Pi.single 1 1))), u x⟫_ℂ).re := by
    rw [betaC_add, betaC_add, inner_add_left, inner_add_left, Complex.add_re, Complex.add_re]
    ring
  have hrearr := hn_rearrange
    (fderiv ℝ u x (Pi.single 0 1))
    (fderiv ℝ u x (Pi.single 1 1))
    (fderiv ℝ u x (Pi.single 2 1))
    (u x) ((x 2)⁻¹)
  rw [← hHN] at hrearr
  have hrhs :
      (⟪betaC (fderiv ℝ u x (Pi.single 2 1) +
        CtanC 0 (fderiv ℝ u x (Pi.single 0 1)) +
        CtanC 1 (fderiv ℝ u x (Pi.single 1 1))), u x⟫_ℂ).re =
      (x 2)⁻¹ * (‖u x‖ ^ 2 + ((1 : ℝ) / 9) * ‖alphaC (alphaC (u x)) - u x‖ ^ 2) +
        (⟪betaC (-(G 2 (HN u x))), u x⟫_ℂ).re := by
    rw [hrearr, betaC_add, betaC_real_smul, inner_add_left, Complex.add_re,
      re_inner_real_smul_left, beta_alpha_re]
  change 2 * (⟪betaC (fderiv ℝ u x (Pi.single 2 1)), u x⟫_ℂ).re +
      (2 * (⟪betaC (CtanC 0 (fderiv ℝ u x (Pi.single 0 1))), u x⟫_ℂ).re +
        2 * (⟪betaC (CtanC 1 (fderiv ℝ u x (Pi.single 1 1))), u x⟫_ℂ).re) =
    (2 / x 2) * (‖u x‖ ^ 2 + ((1 : ℝ) / 9) * ‖alphaC (alphaC (u x)) - u x‖ ^ 2) +
      2 * (⟪betaC (-(G 2 (HN u x))), u x⟫_ℂ).re
  rw [div_eq_mul_inv]
  linear_combination 2 * hcomb + 2 * hrhs
end Input2OrdinaryCurrentDivergence143

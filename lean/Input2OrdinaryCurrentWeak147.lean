import Input2OrdinaryCurrentDivergence143
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
set_option autoImplicit false
open Set MeasureTheory KWSzaHtail258
open scoped BigOperators InnerProductSpace ContDiff
namespace Input2OrdinaryCurrentWeak147

open Input2OrdinaryModelPolynomial141
open Input2OrdinaryModelCurrent141
open Input2OrdinaryCurrentDivergence143

/-! Compactly tested weak spatial current divergence identity on `{p : Fin 3 → ℝ | 0 < p 2}`.
Derived from `Input2OrdinaryCurrentDivergence143` (`ordinary_current_divergence`, `fderiv_comp_herm`,
`fderiv_re_inner_herm`), `Input2OrdinaryModelCurrent141` (`beta_herm`, `beta_Ctan_herm`, `adj_add`,
`adj_smul`), and `Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts`
(`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`). -/

theorem support_fderiv_apply_subset_tsupport
    (phi : (Fin 3 → ℝ) → ℝ) (v : Fin 3 → ℝ) :
    Function.support (fun p : Fin 3 → ℝ => fderiv ℝ phi p v) ⊆ tsupport phi := by
  intro p hp
  apply support_fderiv_subset ℝ
  intro h0
  apply hp
  change fderiv ℝ phi p v = 0
  rw [h0]
  rfl

theorem tsupport_fderiv_apply_subset_tsupport
    (phi : (Fin 3 → ℝ) → ℝ) (v : Fin 3 → ℝ) :
    tsupport (fun p : Fin 3 → ℝ => fderiv ℝ phi p v) ⊆ tsupport phi :=
  closure_minimal (support_fderiv_apply_subset_tsupport phi v) isClosed_closure

theorem hasCompactSupport_fderiv_apply_of_hasCompactSupport
    {phi : (Fin 3 → ℝ) → ℝ} (hc : HasCompactSupport phi) (v : Fin 3 → ℝ) :
    HasCompactSupport (fun p : Fin 3 → ℝ => fderiv ℝ phi p v) :=
  hc.mono' (support_fderiv_apply_subset_tsupport phi v)

theorem hasCompactSupport_mul_of_right {f g : (Fin 3 → ℝ) → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun p : Fin 3 → ℝ => f p * g p) :=
  HasCompactSupport.mul_left hg

theorem continuous_of_herm {T : CValue → CValue}
    (hTh : ∀ z w : CValue, ⟪T z, w⟫_ℂ = ⟪z, T w⟫_ℂ) :
    Continuous T := by
  have hstar : ∀ w z : CValue, ⟪w, T z⟫_ℂ = ⟪T w, z⟫_ℂ := fun w z => (hTh w z).symm
  let L_lm : CValue →ₗ[ℂ] CValue :=
    { toFun := T
      map_add' := adj_add hstar
      map_smul' := fun c z => by simp only [RingHom.id_apply, adj_smul hstar c z] }
  let L : CValue →L[ℝ] CValue := (LinearMap.toContinuousLinearMap L_lm).restrictScalars ℝ
  exact L.continuous

theorem differentiable_re_inner_herm {T : CValue → CValue}
    (hTh : ∀ z w : CValue, ⟪T z, w⟫_ℂ = ⟪z, T w⟫_ℂ)
    {u : (Fin 3 → ℝ) → CValue} (hu : ContDiff ℝ 1 u) :
    Differentiable ℝ (fun p : Fin 3 → ℝ => (⟪T (u p), u p⟫_ℂ).re) := by
  have hud : Differentiable ℝ u := hu.differentiable le_rfl
  intro x
  obtain ⟨hTu, _⟩ := fderiv_comp_herm hTh u x (hud x)
  have hinner : DifferentiableAt ℝ (fun p : Fin 3 → ℝ => ⟪T (u p), u p⟫_ℂ) x :=
    hTu.inner ℂ (hud x)
  exact (Complex.reCLM.hasFDerivAt.comp x hinner.hasFDerivAt).differentiableAt

theorem continuous_fderiv_re_inner_herm {T : CValue → CValue}
    (hTh : ∀ z w : CValue, ⟪T z, w⟫_ℂ = ⟪z, T w⟫_ℂ)
    {u : (Fin 3 → ℝ) → CValue} (hu : ContDiff ℝ 1 u) (v : Fin 3 → ℝ) :
    Continuous (fun p : Fin 3 → ℝ =>
      fderiv ℝ (fun q : Fin 3 → ℝ => (⟪T (u q), u q⟫_ℂ).re) p v) := by
  have hud : Differentiable ℝ u := hu.differentiable le_rfl
  have hfeq : (fun p : Fin 3 → ℝ =>
      fderiv ℝ (fun q : Fin 3 → ℝ => (⟪T (u q), u q⟫_ℂ).re) p v) =
      (fun p : Fin 3 → ℝ => 2 * (⟪T (fderiv ℝ u p v), u p⟫_ℂ).re) := by
    funext p
    exact fderiv_re_inner_herm hTh u p v (hud p)
  rw [hfeq]
  have hdu : Continuous (fun p : Fin 3 → ℝ => fderiv ℝ u p v) :=
    (hu.continuous_fderiv le_rfl).clm_apply continuous_const
  have hTdu : Continuous (fun p : Fin 3 → ℝ => T (fderiv ℝ u p v)) :=
    (continuous_of_herm hTh).comp hdu
  have hinner : Continuous (fun p : Fin 3 → ℝ => ⟪T (fderiv ℝ u p v), u p⟫_ℂ) :=
    Continuous.inner (𝕜 := ℂ) hTdu hu.continuous
  exact continuous_const.mul (Complex.continuous_re.comp hinner)

theorem ibp_re_inner_herm {T : CValue → CValue}
    (hTh : ∀ z w : CValue, ⟪T z, w⟫_ℂ = ⟪z, T w⟫_ℂ)
    {u : (Fin 3 → ℝ) → CValue} (hu : ContDiff ℝ 1 u)
    {phi : (Fin 3 → ℝ) → ℝ} (hphi : ContDiff ℝ 1 phi)
    (hc : HasCompactSupport phi) (v : Fin 3 → ℝ) :
    Integrable (fun p : Fin 3 → ℝ => (⟪T (u p), u p⟫_ℂ).re * fderiv ℝ phi p v) volume ∧
      Integrable (fun p : Fin 3 → ℝ =>
        fderiv ℝ (fun q : Fin 3 → ℝ => (⟪T (u q), u q⟫_ℂ).re) p v * phi p) volume ∧
      (∫ p : Fin 3 → ℝ, (⟪T (u p), u p⟫_ℂ).re * fderiv ℝ phi p v) =
        -(∫ p : Fin 3 → ℝ,
          fderiv ℝ (fun q : Fin 3 → ℝ => (⟪T (u q), u q⟫_ℂ).re) p v * phi p) := by
  have hf_diff : Differentiable ℝ (fun p : Fin 3 → ℝ => (⟪T (u p), u p⟫_ℂ).re) :=
    differentiable_re_inner_herm hTh hu
  have hf_cont : Continuous (fun p : Fin 3 → ℝ => (⟪T (u p), u p⟫_ℂ).re) :=
    hf_diff.continuous
  have hdf_cont : Continuous (fun p : Fin 3 → ℝ =>
      fderiv ℝ (fun q : Fin 3 → ℝ => (⟪T (u q), u q⟫_ℂ).re) p v) :=
    continuous_fderiv_re_inner_herm hTh hu v
  have hg_diff : Differentiable ℝ phi := hphi.differentiable le_rfl
  have hg_cont : Continuous phi := hphi.continuous
  have hdg_cont : Continuous (fun p : Fin 3 → ℝ => fderiv ℝ phi p v) :=
    (hphi.continuous_fderiv le_rfl).clm_apply continuous_const
  have hdg_cs : HasCompactSupport (fun p : Fin 3 → ℝ => fderiv ℝ phi p v) :=
    hasCompactSupport_fderiv_apply_of_hasCompactSupport hc v
  have hfg' : Integrable (fun p : Fin 3 → ℝ => (⟪T (u p), u p⟫_ℂ).re * fderiv ℝ phi p v) volume :=
    (hf_cont.mul hdg_cont).integrable_of_hasCompactSupport (hasCompactSupport_mul_of_right hdg_cs)
  have hf'g : Integrable (fun p : Fin 3 → ℝ =>
      fderiv ℝ (fun q : Fin 3 → ℝ => (⟪T (u q), u q⟫_ℂ).re) p v * phi p) volume :=
    (hdf_cont.mul hg_cont).integrable_of_hasCompactSupport (hasCompactSupport_mul_of_right hc)
  have hfg : Integrable (fun p : Fin 3 → ℝ => (⟪T (u p), u p⟫_ℂ).re * phi p) volume :=
    (hf_cont.mul hg_cont).integrable_of_hasCompactSupport (hasCompactSupport_mul_of_right hc)
  refine ⟨hfg', hf'g, ?_⟩
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg hf_diff hg_diff

theorem ordinary_current_weak_test
    (u : (Fin 3 → ℝ) → CValue) (hu : ContDiff ℝ 1 u)
    (phi : (Fin 3 → ℝ) → ℝ) (hphi : ContDiff ℝ 1 phi)
    (hc : HasCompactSupport phi)
    (hpos : tsupport phi ⊆ {p : Fin 3 → ℝ | 0 < p 2}) :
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
  let L : (Fin 3 → ℝ) → ℝ := fun p =>
    (⟪beta (u p), u p⟫_ℂ).re *
        fderiv ℝ phi p (Pi.single (2 : Fin 3) 1) +
      ∑ j : Fin 2,
        (⟪beta (Ctan j.castSucc (u p)), u p⟫_ℂ).re *
          fderiv ℝ phi p (Pi.single j.castSucc 1)
  let F : (Fin 3 → ℝ) → ℝ := fun p =>
    ((2 / p 2) * (‖u p‖ ^ 2 + ((1 : ℝ) / 9) *
      ‖alpha (alpha (u p)) - u p‖ ^ 2) +
      2 * (⟪beta (-(G 2 (HN u p))), u p⟫_ℂ).re) * phi p
  Integrable L volume ∧ Integrable F volume ∧
    (∫ p : (Fin 3 → ℝ), L p) = -(∫ p : (Fin 3 → ℝ), F p) := by
  intro G M alpha beta Ctan HN L F
  obtain ⟨hL2, hR2, hibp2⟩ :=
    ibp_re_inner_herm beta_herm hu hphi hc (Pi.single (2 : Fin 3) 1)
  obtain ⟨hL0, hR0, hibp0⟩ :=
    ibp_re_inner_herm (beta_Ctan_herm 0 (by decide)) hu hphi hc (Pi.single (0 : Fin 3) 1)
  obtain ⟨hL1, hR1, hibp1⟩ :=
    ibp_re_inner_herm (beta_Ctan_herm 1 (by decide)) hu hphi hc (Pi.single (1 : Fin 3) 1)
  have hL_eq : L = fun p : Fin 3 → ℝ =>
      (⟪betaC (u p), u p⟫_ℂ).re * fderiv ℝ phi p (Pi.single (2 : Fin 3) 1) +
        ((⟪betaC (CtanC 0 (u p)), u p⟫_ℂ).re * fderiv ℝ phi p (Pi.single (0 : Fin 3) 1) +
          (⟪betaC (CtanC 1 (u p)), u p⟫_ℂ).re * fderiv ℝ phi p (Pi.single (1 : Fin 3) 1)) := by
    funext p
    dsimp only [L, beta, Ctan]
    rw [Fin.sum_univ_two]
    rfl
  have hF_eq : F = fun p : Fin 3 → ℝ =>
      fderiv ℝ (fun q : Fin 3 → ℝ => (⟪betaC (u q), u q⟫_ℂ).re) p (Pi.single (2 : Fin 3) 1) * phi p +
        (fderiv ℝ (fun q : Fin 3 → ℝ => (⟪betaC (CtanC 0 (u q)), u q⟫_ℂ).re) p (Pi.single (0 : Fin 3) 1) * phi p +
          fderiv ℝ (fun q : Fin 3 → ℝ => (⟪betaC (CtanC 1 (u q)), u q⟫_ℂ).re) p (Pi.single (1 : Fin 3) 1) * phi p) := by
    funext p
    dsimp only [F, G, M, alpha, beta, Ctan, HN]
    by_cases hp : phi p = 0
    · simp [hp]
    · have hp_supp : p ∈ tsupport phi := subset_tsupport phi hp
      have hp2 : 0 < p 2 := hpos hp_supp
      have hdiv := ordinary_current_divergence u p ((hu.differentiable le_rfl) p) hp2
      dsimp only at hdiv
      rw [Fin.sum_univ_two] at hdiv
      change
        fderiv ℝ (fun q : Fin 3 → ℝ => (⟪betaC (u q), u q⟫_ℂ).re) p (Pi.single (2 : Fin 3) 1) +
          (fderiv ℝ (fun q : Fin 3 → ℝ => (⟪betaC (CtanC 0 (u q)), u q⟫_ℂ).re) p (Pi.single (0 : Fin 3) 1) +
            fderiv ℝ (fun q : Fin 3 → ℝ => (⟪betaC (CtanC 1 (u q)), u q⟫_ℂ).re) p (Pi.single (1 : Fin 3) 1)) =
        (2 / p 2) * (‖u p‖ ^ 2 + ((1 : ℝ) / 9) * ‖alphaC (alphaC (u p)) - u p‖ ^ 2) +
          2 * (⟪betaC (-(KWPairPrincipal314.principal 2
            ((∑ j : Fin 3, KWPairPrincipal314.principal j (fderiv ℝ u p (Pi.single j 1))) +
              (p 2)⁻¹ • Input2OrdinaryPhaseAlgebra139.Cm 0
                (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) (u p)))), u p⟫_ℂ).re at hdiv
      change (((2 / p 2) * (‖u p‖ ^ 2 + ((1 : ℝ) / 9) * ‖alphaC (alphaC (u p)) - u p‖ ^ 2) +
          2 * (⟪betaC (-(KWPairPrincipal314.principal 2
            ((∑ j : Fin 3, KWPairPrincipal314.principal j (fderiv ℝ u p (Pi.single j 1))) +
              (p 2)⁻¹ • Input2OrdinaryPhaseAlgebra139.Cm 0
                (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) (u p)))), u p⟫_ℂ).re) * phi p) = _
      rw [← hdiv]
      ring
  have hL_int : Integrable L volume := by
    rw [hL_eq]
    exact hL2.add'' (hL0.add'' hL1)
  have hF_int : Integrable F volume := by
    rw [hF_eq]
    exact hR2.add'' (hR0.add'' hR1)
  have hL_int_eq : (∫ p : Fin 3 → ℝ, L p) =
      (∫ p : Fin 3 → ℝ, (⟪betaC (u p), u p⟫_ℂ).re * fderiv ℝ phi p (Pi.single (2 : Fin 3) 1)) +
        ((∫ p : Fin 3 → ℝ, (⟪betaC (CtanC 0 (u p)), u p⟫_ℂ).re * fderiv ℝ phi p (Pi.single (0 : Fin 3) 1)) +
          (∫ p : Fin 3 → ℝ, (⟪betaC (CtanC 1 (u p)), u p⟫_ℂ).re * fderiv ℝ phi p (Pi.single (1 : Fin 3) 1))) := by
    rw [hL_eq]
    dsimp only
    rw [integral_add hL2 (hL0.add'' hL1), integral_add hL0 hL1]
  have hF_int_eq : (∫ p : Fin 3 → ℝ, F p) =
      (∫ p : Fin 3 → ℝ, fderiv ℝ (fun q : Fin 3 → ℝ => (⟪betaC (u q), u q⟫_ℂ).re) p (Pi.single (2 : Fin 3) 1) * phi p) +
        ((∫ p : Fin 3 → ℝ, fderiv ℝ (fun q : Fin 3 → ℝ => (⟪betaC (CtanC 0 (u q)), u q⟫_ℂ).re) p (Pi.single (0 : Fin 3) 1) * phi p) +
          (∫ p : Fin 3 → ℝ, fderiv ℝ (fun q : Fin 3 → ℝ => (⟪betaC (CtanC 1 (u q)), u q⟫_ℂ).re) p (Pi.single (1 : Fin 3) 1) * phi p)) := by
    rw [hF_eq]
    dsimp only
    rw [integral_add hR2 (hR0.add'' hR1), integral_add hR0 hR1]
  refine ⟨hL_int, hF_int, ?_⟩
  linarith [hL_int_eq, hF_int_eq, hibp2, hibp0, hibp1]
end Input2OrdinaryCurrentWeak147

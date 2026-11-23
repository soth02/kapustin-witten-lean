import Input2ActualAngularPrincipal268
import Input2TangentialSkew481
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped InnerProductSpace BigOperators

namespace Input2PrincipalIBP481

/-! ## The real-bilinear continuous complex pairing `Bi z w = ⟪z, w⟫_ℂ`

Built with `LinearMap.mk₂ ℝ` (additivity from `inner_add_left/right`, real homogeneity from
`RCLike.real_smul_eq_coe_smul` and `inner_smul_real_left/right`) and made continuous with
`LinearMap.mkContinuous₂` and the Cauchy-Schwarz bound `norm_inner_le_norm` (constant `1`). -/

/-- The conjugate-first complex inner product of `CValue`, as a continuous `ℝ`-bilinear map. -/
noncomputable def pairingCLM : CValue →L[ℝ] CValue →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun z w : CValue => ⟪z, w⟫_ℂ)
      (fun z₁ z₂ w => inner_add_left z₁ z₂ w)
      (fun c z w => by
        show ⟪c • z, w⟫_ℂ = c • ⟪z, w⟫_ℂ
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c z, inner_smul_real_left])
      (fun z w₁ w₂ => inner_add_right z w₁ w₂)
      (fun c z w => by
        show ⟪z, c • w⟫_ℂ = c • ⟪z, w⟫_ℂ
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c w, inner_smul_real_right]))
    1 (fun z w => by
      rw [one_mul]
      exact norm_inner_le_norm z w)

theorem pairingCLM_apply (z w : CValue) : pairingCLM z w = ⟪z, w⟫_ℂ := rfl

/-! ## Linearity of the literal coefficient `tangentialC n j` in the fibre variable

Additivity and complex homogeneity follow from the accepted skew identity
`Input2TangentialSkew481.tangentialC_skew` and `ext_inner_right`. -/

theorem tangentialC_add (n : Fin 3 → ℝ) (j : Fin 3) (z w : CValue) :
    Input2ActualAngularPrincipal268.tangentialC n j (z + w) =
      Input2ActualAngularPrincipal268.tangentialC n j z +
        Input2ActualAngularPrincipal268.tangentialC n j w := by
  refine ext_inner_right (𝕜 := ℂ) fun v => ?_
  simp only [inner_add_left, Input2TangentialSkew481.tangentialC_skew, neg_add]

theorem tangentialC_smul (n : Fin 3 → ℝ) (j : Fin 3) (c : ℂ) (z : CValue) :
    Input2ActualAngularPrincipal268.tangentialC n j (c • z) =
      c • Input2ActualAngularPrincipal268.tangentialC n j z := by
  refine ext_inner_right (𝕜 := ℂ) fun v => ?_
  simp only [inner_smul_left, Input2TangentialSkew481.tangentialC_skew, mul_neg]

/-- Linearity in the ambient point, from the accepted `coefficientCLM_apply`. -/
theorem tangentialC_coord_add (j : Fin 3) (y y' : Euc3) (z : CValue) :
    Input2ActualAngularPrincipal268.tangentialC (fun i => (y + y') i) j z =
      Input2ActualAngularPrincipal268.tangentialC (fun i => y i) j z +
        Input2ActualAngularPrincipal268.tangentialC (fun i => y' i) j z := by
  rw [← Input2TangentialSkew481.coefficientCLM_apply j z (y + y'),
    ← Input2TangentialSkew481.coefficientCLM_apply j z y,
    ← Input2TangentialSkew481.coefficientCLM_apply j z y', map_add]

theorem tangentialC_coord_smul (j : Fin 3) (c : ℝ) (y : Euc3) (z : CValue) :
    Input2ActualAngularPrincipal268.tangentialC (fun i => (c • y) i) j z =
      c • Input2ActualAngularPrincipal268.tangentialC (fun i => y i) j z := by
  rw [← Input2TangentialSkew481.coefficientCLM_apply j z (c • y),
    ← Input2TangentialSkew481.coefficientCLM_apply j z y, map_smul]

/-- `z ↦ C_j(y) z` as a continuous real-linear map (finite-dimensional source). -/
noncomputable def coeffLin (j : Fin 3) (y : Euc3) : CValue →L[ℝ] CValue :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Input2ActualAngularPrincipal268.tangentialC (fun i => y i) j z
      map_add' := fun z w => tangentialC_add _ j z w
      map_smul' := fun c z => by
        show Input2ActualAngularPrincipal268.tangentialC (fun i => y i) j (c • z) =
          c • Input2ActualAngularPrincipal268.tangentialC (fun i => y i) j z
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c z, tangentialC_smul,
          ← RCLike.real_smul_eq_coe_smul (K := ℂ) c] }

theorem coeffLin_apply (j : Fin 3) (y : Euc3) (z : CValue) :
    coeffLin j y z = Input2ActualAngularPrincipal268.tangentialC (fun i => y i) j z := rfl

/-- `(y, z) ↦ C_j(y) z` as a continuous real-bilinear map. -/
noncomputable def coeffBil (j : Fin 3) : Euc3 →L[ℝ] CValue →L[ℝ] CValue :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => coeffLin j y
      map_add' := fun y y' => by
        refine ContinuousLinearMap.ext fun z => ?_
        rw [ContinuousLinearMap.add_apply, coeffLin_apply, coeffLin_apply, coeffLin_apply]
        exact tangentialC_coord_add j y y' z
      map_smul' := fun c y => by
        refine ContinuousLinearMap.ext fun z => ?_
        rw [ContinuousLinearMap.smul_apply, RingHom.id_apply, coeffLin_apply, coeffLin_apply]
        exact tangentialC_coord_smul j c y z }

theorem coeffBil_apply (j : Fin 3) (y : Euc3) (z : CValue) :
    coeffBil j y z = Input2ActualAngularPrincipal268.tangentialC (fun i => y i) j z := rfl

/-- The accepted axis-derivative cancellation, in evaluated form. -/
theorem coeffBil_axis_zero (j : Fin 3) (z : CValue) :
    coeffBil j ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) z = 0 := by
  have h := Input2TangentialSkew481.tangentialC_axis_deriv_zero j z 0
  rw [Input2TangentialSkew481.coefficient_fderiv] at h
  rw [coeffBil_apply]
  exact h

/-! ## The moving-coefficient field `f_j x = C_j(x) F(x)` -/

theorem field_contDiff (j : Fin 3) {F : Euc3 → CValue} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun x : Euc3 => Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j (F x)) :=
  (coeffBil j).contDiff.clm_apply hF

theorem field_hasCompactSupport (j : Fin 3) {F : Euc3 → CValue} (hFc : HasCompactSupport F) :
    HasCompactSupport
      (fun x : Euc3 => Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j (F x)) := by
  refine hFc.mono (Function.support_subset_iff'.2 fun x hx => ?_)
  rw [Function.nmem_support.1 hx, ← coeffBil_apply, map_zero]

/-- Product rule plus the accepted axis cancellation: only `C_j(x) ∂_j F` survives. -/
theorem field_fderiv_axis (j : Fin 3) {F : Euc3 → CValue} (hF : ContDiff ℝ 1 F) (x : Euc3) :
    fderiv ℝ (fun y : Euc3 => Input2ActualAngularPrincipal268.tangentialC (fun i => y i) j (F y)) x
        ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) =
      Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
        (fderiv ℝ F x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))) := by
  have hd : HasFDerivAt (fun y : Euc3 => coeffBil j y (F y))
      ((coeffBil j).precompR Euc3 x (fderiv ℝ F x) +
        (coeffBil j).precompL Euc3 (ContinuousLinearMap.id ℝ Euc3) (F x)) x := by
    exact (coeffBil j).hasFDerivAt_of_bilinear (hasFDerivAt_id x)
      ((hF.differentiable le_rfl) x).hasFDerivAt
  have he : (fun y : Euc3 => Input2ActualAngularPrincipal268.tangentialC (fun i => y i) j (F y)) =
      (fun y : Euc3 => coeffBil j y (F y)) := rfl
  rw [he, hd.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.id_apply, coeffBil_axis_zero, add_zero]
  rfl

/-! ## Integrability of continuous compactly supported pairings -/

theorem integrable_pairing {a b : Euc3 → CValue} (ha : Continuous a) (hb : Continuous b)
    (hs : HasCompactSupport a ∨ HasCompactSupport b) :
    Integrable (fun x => pairingCLM (a x) (b x)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (pairingCLM.continuous.comp ha).clm_apply hb
  · rcases hs with h | h
    · refine h.mono (Function.support_subset_iff'.2 fun x hx => ?_)
      rw [Function.nmem_support.1 hx, map_zero, ContinuousLinearMap.zero_apply]
    · refine h.mono (Function.support_subset_iff'.2 fun x hx => ?_)
      rw [Function.nmem_support.1 hx, map_zero]

theorem integrable_inner {a b : Euc3 → CValue} (ha : Continuous a) (hb : Continuous b)
    (hs : HasCompactSupport a ∨ HasCompactSupport b) :
    Integrable (fun x => ⟪a x, b x⟫_ℂ) :=
  integrable_pairing ha hb hs

theorem continuous_axis_fderiv {F : Euc3 → CValue} (hF : ContDiff ℝ 1 F) (j : Fin 3) :
    Continuous (fun x => fderiv ℝ F x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))) :=
  (hF.continuous_fderiv le_rfl).clm_apply continuous_const

/-- The third integrability premise `hfg` of the pinned IBP theorem (omitted by the source
packet, review F1), for the `f_j, G` of the proof. -/
theorem principal_ibp_hfg (j : Fin 3) {F G : Euc3 → CValue} (hF : ContDiff ℝ 1 F)
    (hG : ContDiff ℝ 1 G) (hFc : HasCompactSupport F) :
    Integrable (fun x => pairingCLM
      (Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j (F x)) (G x)) :=
  integrable_pairing (field_contDiff j hF).continuous hG.continuous
    (Or.inl (field_hasCompactSupport j hFc))

/-- One axis: `∫ ⟪C_j ∂_j F, G⟫ = ∫ ⟪F, C_j ∂_j G⟫`. -/
theorem principal_axis_ibp (j : Fin 3) (F G : Euc3 → CValue)
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hFc : HasCompactSupport F) (hGc : HasCompactSupport G) :
    ∫ x, ⟪Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
        (fderiv ℝ F x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))), G x⟫_ℂ =
      ∫ x, ⟪F x, Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
        (fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))⟫_ℂ := by
  have hfj := field_contDiff j hF
  have h1 : Integrable (fun x => pairingCLM
      (fderiv ℝ (fun y : Euc3 => Input2ActualAngularPrincipal268.tangentialC (fun i => y i) j (F y))
        x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))) (G x)) :=
    integrable_pairing (continuous_axis_fderiv hfj j) hG.continuous (Or.inr hGc)
  have h2 : Integrable (fun x => pairingCLM
      (Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j (F x))
      (fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) :=
    integrable_pairing hfj.continuous (continuous_axis_fderiv hG j)
      (Or.inl (field_hasCompactSupport j hFc))
  have h3 := principal_ibp_hfg j hF hG hFc
  have key := integral_bilinear_fderiv_right_eq_neg_left_of_integrable h1 h2 h3
    (hfj.differentiable le_rfl) (hG.differentiable le_rfl)
  simp only [field_fderiv_axis j hF] at key
  simp only [pairingCLM_apply] at key
  have hL : ∫ x, ⟪Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j (F x),
        fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))⟫_ℂ =
      -∫ x, ⟪F x, Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
        (fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))⟫_ℂ := by
    rw [← integral_neg]
    congr 1
    funext x
    exact Input2TangentialSkew481.tangentialC_skew _ j _ _
  rw [hL] at key
  exact (neg_inj.1 key).symm

theorem continuous_coeff_axis {F : Euc3 → CValue} (hF : ContDiff ℝ 1 F) (j : Fin 3) :
    Continuous (fun x : Euc3 => Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
      (fderiv ℝ F x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) :=
  (coeffBil j).continuous.clm_apply (continuous_axis_fderiv hF j)

theorem integrable_principal_left (j : Fin 3) {F G : Euc3 → CValue}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) :
    Integrable (fun x => ⟪Input2ActualAngularPrincipal268.tangentialC
      (fun i => x i) j (fderiv ℝ F x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))),
      G x⟫_ℂ) :=
  integrable_inner (continuous_coeff_axis hF j) hG.continuous (Or.inr hGc)

theorem integrable_principal_right (j : Fin 3) {F G : Euc3 → CValue}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hFc : HasCompactSupport F) :
    Integrable (fun x => ⟪F x, Input2ActualAngularPrincipal268.tangentialC
      (fun i => x i) j (fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))⟫_ℂ) :=
  integrable_inner hF.continuous (continuous_coeff_axis hG j) (Or.inl hFc)

theorem principal_sum_ibp (F G : Euc3 → CValue)
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hFc : HasCompactSupport F) (hGc : HasCompactSupport G) :
    ∫ x, ⟪∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
        (fderiv ℝ F x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))), G x⟫_ℂ =
      ∫ x, ⟪F x, ∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
        (fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))⟫_ℂ := by
  have hsl : ∀ x : Euc3, ⟪∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
        (fderiv ℝ F x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))), G x⟫_ℂ =
      ∑ j : Fin 3, ⟪Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
        (fderiv ℝ F x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))), G x⟫_ℂ :=
    fun x => sum_inner _ _ _
  have hsr : ∀ x : Euc3, ⟪F x, ∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC
        (fun i => x i) j (fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))⟫_ℂ =
      ∑ j : Fin 3, ⟪F x, Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
        (fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))⟫_ℂ :=
    fun x => inner_sum _ _ _
  simp only [hsl, hsr]
  rw [integral_finset_sum Finset.univ (fun j _ => integrable_principal_left j hF hG hGc),
    integral_finset_sum Finset.univ (fun j _ => integrable_principal_right j hF hG hFc)]
  exact Finset.sum_congr rfl fun j _ => principal_axis_ibp j F G hF hG hFc hGc

end Input2PrincipalIBP481

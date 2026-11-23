import Input2AngularFullActionLinearity336

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946

namespace Input2MeridianBPackage454

theorem meridian_B_package (gc : CValue → CValue)
    (hgadd : ∀ z w : CValue, gc (z + w) = gc z + gc w)
    (hgsmul : ∀ (c : ℂ) (z : CValue), gc (c • z) = c • gc z)
    (κ : ℂ) :
    ∃ B : ℝ → CValue →L[ℝ] CValue,
      (∀ (b : ℝ) (φ : CValue), B b φ =
        -((((Real.sqrt (1 - b ^ 2))⁻¹ : ℝ) : ℂ) •
            (((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)) +
              ((b : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)))) -
          Input2ActualRadialClifford268.radialGamma
            (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
            (Input2ChargeOnePotentialClifford269.complexPot
              (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
              (b⁻¹ + b) (b⁻¹) (Real.sqrt (1 - b ^ 2)) 0 φ) - φ) ∧
      (∀ (b : ℝ) (c : ℂ) (φ : CValue), B b (c • φ) = c • B b φ) := by
  let f : ℝ → CValue → CValue := fun b φ =>
    -((((Real.sqrt (1 - b ^ 2))⁻¹ : ℝ) : ℂ) •
      (((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) • KWPairPrincipal314.principal 0
        (KWPairPrincipal314.principal 1 (gc φ - κ • φ)) +
       ((b : ℝ) : ℂ) • KWPairPrincipal314.principal 2
        (KWPairPrincipal314.principal 1 (gc φ - κ • φ)))) -
    Input2ActualRadialClifford268.radialGamma
      (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
      (Input2ChargeOnePotentialClifford269.complexPot
        (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
        (b⁻¹ + b) (b⁻¹) (Real.sqrt (1 - b ^ 2)) 0 φ) - φ
  have ha (b : ℝ) (z w : CValue) : f b (z + w) = f b z + f b w := by
    dsimp [f]
    simp only [hgadd, smul_add, add_sub_add_comm,
      KWLeibSmul359.principal_add,
      Input2AngularFullActionLinearity336.complexPot_add,
      Input2ChargeOnePotentialClifford269.model_radialGamma_add]
    abel
  have hs (b : ℝ) (c : ℂ) (z : CValue) : f b (c • z) = c • f b z := by
    dsimp [f]
    rw [hgsmul, smul_comm κ c, ← smul_sub]
    simp only [KWLeibSmul359.principal_smul,
      Input2AngularFullActionLinearity336.complexPot_smul,
      Input2ChargeOnePotentialClifford269.model_radialGamma_smul]
    simp only [smul_add, smul_neg, smul_sub, smul_comm _ c]
  let L : ℝ → CValue →ₗ[ℝ] CValue := fun b =>
    { toFun := f b
      map_add' := ha b
      map_smul' := fun r z => by simpa only [Complex.coe_smul] using hs b (r : ℂ) z }
  refine ⟨fun b => LinearMap.toContinuousLinearMap (L b), ?_, ?_⟩
  · intro b φ
    rfl
  · intro b c φ
    exact hs b c φ

end Input2MeridianBPackage454

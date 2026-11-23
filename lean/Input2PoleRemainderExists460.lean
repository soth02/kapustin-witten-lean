import Input2AngularFullActionLinearity336

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946

namespace Input2PoleRemainderExists460

theorem pole_remainder_exists (gc : CValue → CValue)
    (hgadd : ∀ z w : CValue, gc (z + w) = gc z + gc w)
    (hgsmul : ∀ (c : ℂ) (z : CValue), gc (c • z) = c • gc z)
    (κ μ : ℂ) :
    ∃ G : ℝ → CValue →L[ℝ] CValue, ∀ (r : ℝ) (u : CValue), G r u =
      -((((Real.sqrt (1 - r ^ 2))⁻¹ : ℝ) : ℂ) •
        KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2
          (μ • u +
            KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1
              (gc u - κ • u)) +
            Input2ActualRadialClifford268.radialGamma
              (![r, 0, Real.sqrt (1 - r ^ 2)] : Fin 3 → ℝ)
              (Input2ChargeOnePotentialClifford269.complexPot
                (![r, 0, Real.sqrt (1 - r ^ 2)] : Fin 3 → ℝ)
                ((Real.sqrt (1 - r ^ 2))⁻¹ + Real.sqrt (1 - r ^ 2))
                ((Real.sqrt (1 - r ^ 2))⁻¹) r 0 u) +
            u))) := by
  let f : ℝ → CValue → CValue := fun r u =>
    -((((Real.sqrt (1 - r ^ 2))⁻¹ : ℝ) : ℂ) •
      KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2
        (μ • u +
          KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1
            (gc u - κ • u)) +
          Input2ActualRadialClifford268.radialGamma
            (![r, 0, Real.sqrt (1 - r ^ 2)] : Fin 3 → ℝ)
            (Input2ChargeOnePotentialClifford269.complexPot
              (![r, 0, Real.sqrt (1 - r ^ 2)] : Fin 3 → ℝ)
              ((Real.sqrt (1 - r ^ 2))⁻¹ + Real.sqrt (1 - r ^ 2))
              ((Real.sqrt (1 - r ^ 2))⁻¹) r 0 u) + u)))
  have ha (r : ℝ) (z w : CValue) : f r (z + w) = f r z + f r w := by
    dsimp [f]
    simp only [hgadd, smul_add, add_sub_add_comm,
      KWLeibSmul359.principal_add,
      Input2AngularFullActionLinearity336.complexPot_add,
      Input2ChargeOnePotentialClifford269.model_radialGamma_add]
    abel
  have hs (r : ℝ) (c : ℂ) (z : CValue) : f r (c • z) = c • f r z := by
    dsimp [f]
    rw [hgsmul, smul_comm κ c, ← smul_sub, smul_comm μ c]
    simp only [KWLeibSmul359.principal_smul,
      Input2AngularFullActionLinearity336.complexPot_smul,
      Input2ChargeOnePotentialClifford269.model_radialGamma_smul]
    rw [← smul_add, ← smul_add, ← smul_add]
    simp only [KWLeibSmul359.principal_smul, smul_comm _ c, smul_neg]
  let L : ℝ → CValue →ₗ[ℝ] CValue := fun r =>
    { toFun := f r
      map_add' := ha r
      map_smul' := fun t z => by simpa only [Complex.coe_smul] using hs r (t : ℂ) z }
  refine ⟨fun r => LinearMap.toContinuousLinearMap (L r), ?_⟩
  intro r u
  rfl


end Input2PoleRemainderExists460

import Input2MeridianAb443
import Input2ComplexPotDecomp458

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946

namespace Input2EquatorCollarPackage470

theorem T_T_apply (z : CValue) :
    Input2MeridianAb443.T (Input2MeridianAb443.T z) = -z := by
  have hsq : ∀ (j : Fin 3) (v : CValue),
      KWPairPrincipal314.principal j (KWPairPrincipal314.principal j v) = -v := by
    intro j v
    have h := Input2ActualRadialClifford268.principal_anticomm j j v
    rw [if_pos rfl,
      ← two_smul ℂ (KWPairPrincipal314.principal j (KWPairPrincipal314.principal j v))] at h
    have h2 : (2 : ℂ) • KWPairPrincipal314.principal j (KWPairPrincipal314.principal j v) =
        (2 : ℂ) • (-v) := by
      rw [h, smul_neg, ← neg_smul]
    exact smul_right_injective CValue (two_ne_zero : (2 : ℂ) ≠ 0) h2
  have hac : ∀ w : CValue,
      KWPairPrincipal314.principal 2 (KWPairPrincipal314.principal 0 w) =
        -(KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 w)) := by
    intro w
    have h := Input2ActualRadialClifford268.principal_anticomm 2 0 w
    simp only [show (2 : Fin 3) ≠ 0 by decide, if_false] at h
    exact eq_neg_of_add_eq_zero_left h
  have hneg : ∀ (j : Fin 3) (v : CValue),
      KWPairPrincipal314.principal j (-v) = -(KWPairPrincipal314.principal j v) :=
    fun j v => (Input2MovingGamma270.principalCLM j).map_neg v
  change KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2
    (KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 z))) = -z
  simp only [hac, hneg, hsq, neg_neg]

theorem equator_collar_of_eq (μ : ℂ) (A B : ℝ → CValue →L[ℝ] CValue)
    (hAeq : ∀ b : ℝ, A b = (-(Real.sqrt (1 - b ^ 2))) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (α0 : CValue →L[ℝ] CValue) (R : ℝ → CValue →L[ℝ] CValue)
    (hRform : ∀ (b : ℝ) (z : CValue), R b z =
      (Real.sqrt (1 - b ^ 2))⁻¹ • Input2MeridianAb443.T (μ • z - B b z) - (1 / b) • α0 z)
    (V V' : ℝ → CValue)
    (heq : ∀ b ∈ Set.Ioo (0 : ℝ) 1, A b (V' b) + B b (V b) = μ • V b)
    {δ : ℝ} (hδ1 : δ < 1) :
    ∀ b ∈ Set.Ioc (0 : ℝ) δ, V' b = (1 / b) • α0 (V b) + R b (V b) := by
  intro b hb
  have hb1 : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb.1, lt_of_le_of_lt hb.2 hδ1⟩
  have hp : 0 < 1 - b ^ 2 := by nlinarith [hb1.1, hb1.2]
  have hr : 0 < Real.sqrt (1 - b ^ 2) := Real.sqrt_pos.mpr hp
  have hA : ∀ y : CValue,
      A b y = (-(Real.sqrt (1 - b ^ 2))) • Input2MeridianAb443.T y := by
    intro y
    rw [hAeq b]
    rfl
  have h1 := heq b hb1
  rw [hA] at h1
  have h2 : (-(Real.sqrt (1 - b ^ 2))) • Input2MeridianAb443.T (V' b) =
      μ • V b - B b (V b) := eq_sub_of_add_eq h1
  have h3 : Real.sqrt (1 - b ^ 2) • V' b =
      Input2MeridianAb443.T (μ • V b - B b (V b)) := by
    rw [← h2, ContinuousLinearMap.map_smul, T_T_apply, smul_neg, neg_smul, neg_neg]
  have h4 : V' b =
      (Real.sqrt (1 - b ^ 2))⁻¹ • Input2MeridianAb443.T (μ • V b - B b (V b)) := by
    rw [← h3, inv_smul_smul₀ hr.ne']
  rw [hRform b (V b), h4]
  abel

theorem equator_alpha_exists :
    ∃ α0 : CValue →L[ℝ] CValue, ∀ z : CValue, α0 z =
      Input2ActualRadialClifford268.radialGamma (![0, 0, 1] : Fin 3 → ℝ)
        (Input2ChargeOnePotentialClifford269.complexPot (![0, 0, 0] : Fin 3 → ℝ) 1 1 1 0 z) := by
  let f : CValue → CValue := fun z =>
    Input2ActualRadialClifford268.radialGamma (![0, 0, 1] : Fin 3 → ℝ)
      (Input2ChargeOnePotentialClifford269.complexPot (![0, 0, 0] : Fin 3 → ℝ) 1 1 1 0 z)
  have ha (z w : CValue) : f (z + w) = f z + f w := by
    dsimp [f]
    simp only [Input2AngularFullActionLinearity336.complexPot_add,
      Input2ChargeOnePotentialClifford269.model_radialGamma_add]
  have hs (c : ℂ) (z : CValue) : f (c • z) = c • f z := by
    dsimp [f]
    simp only [Input2AngularFullActionLinearity336.complexPot_smul,
      Input2ChargeOnePotentialClifford269.model_radialGamma_smul]
  let L : CValue →ₗ[ℝ] CValue :=
    { toFun := f
      map_add' := ha
      map_smul' := fun t z => by simpa only [Complex.coe_smul] using hs (t : ℂ) z }
  exact ⟨LinearMap.toContinuousLinearMap L, fun z => rfl⟩

theorem equator_R_exists (μ : ℂ) (B : ℝ → CValue →L[ℝ] CValue) (α0 : CValue →L[ℝ] CValue) :
    ∃ R : ℝ → CValue →L[ℝ] CValue, ∀ (b : ℝ) (z : CValue), R b z =
      (Real.sqrt (1 - b ^ 2))⁻¹ • Input2MeridianAb443.T (μ • z - B b z) - (1 / b) • α0 z := by
  refine ⟨fun b => (Real.sqrt (1 - b ^ 2))⁻¹ •
      Input2MeridianAb443.T.comp (μ • ContinuousLinearMap.id ℝ CValue - B b) - (1 / b) • α0, ?_⟩
  intro b z
  rfl

end Input2EquatorCollarPackage470

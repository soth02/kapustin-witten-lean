import Input2HtypeZero504
import Input2MeridianInverse459
import Input2MeridianMContinuous459
import Input2GeneratorLinear454
import Input2MeridianHB453
import Input2Polarization454
import Input2GeneratorSkew453
import Input2ComplexPotSymmetric453
import Input2MeridianBContinuous458
import Input2ComplexPotDecomp458

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace Topology
open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra

namespace Input2CoeffPackage522

theorem gc_linear
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z))) :
    (∀ z w : CValue, gc (z + w) = gc z + gc w) ∧
    (∀ (c : ℂ) (z : CValue), gc (c • z) = c • gc z) := by
  exact ⟨fun z w => Input2GeneratorLinear454.generator_add D' hD' Ag hAg gc hgc z w,
    fun c z => Input2GeneratorLinear454.generator_smul D' hD' Ag hAg gc hgc c z⟩

theorem coeff_package
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (κ : ℂ) (k : ℤ)
    (hκ : κ = ((k : ℝ) : ℂ) * Complex.I)
    (A A' Ainv Ainv' B : ℝ → CValue →L[ℝ] CValue)
    (hAeq : ∀ b : ℝ, A b = (-(Real.sqrt (1 - b ^ 2))) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hAdeq : ∀ b : ℝ, A' b = (b / Real.sqrt (1 - b ^ 2)) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hAinveq : ∀ b : ℝ, Ainv b = (Real.sqrt (1 - b ^ 2))⁻¹ •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hAinv'eq : ∀ b : ℝ, Ainv' b = (b / Real.sqrt (1 - b ^ 2) ^ 3) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hBform : ∀ (b : ℝ) (φ : CValue), B b φ =
        -((((Real.sqrt (1 - b ^ 2))⁻¹ : ℝ) : ℂ) •
            (((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)) +
              ((b : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)))) -
          Input2ActualRadialClifford268.radialGamma
            (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
            (Input2ChargeOnePotentialClifford269.complexPot
              (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
              (b⁻¹ + b) (b⁻¹) (Real.sqrt (1 - b ^ 2)) 0 φ) - φ) :
    (ContinuousOn A (Set.Ioo (0 : ℝ) 1) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue, Ainv b (A b z) = z) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue, A b (Ainv b z) = z) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Ainv (Ainv' b) b) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue, Ainv' b z = -Ainv b (A' b (Ainv b z)))) ∧
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : CValue,
      ⟪B b x, y⟫_ℂ - ⟪x, B b y⟫_ℂ = ⟪A' b x, y⟫_ℂ) ∧
    (∃ M : ℝ → CValue →L[ℝ] CValue,
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue,
        M b z = Complex.I • Ainv b z - B b (Ainv b z) + A' b (Ainv b z)) ∧
      ContinuousOn M (Set.Ioo (0 : ℝ) 1)) := by
  obtain ⟨hgadd, hgsmul⟩ := gc_linear D' hD' Ag hAg gc hgc
  have hgskew : ∀ z w : CValue, ⟪gc z, w⟫_ℂ = -⟪z, gc w⟫_ℂ :=
    Input2GeneratorSkew453.generator_skew D' hD' Ag hAg gc hgc
  have hconj : (starRingEnd ℂ) κ = -κ := by
    rw [hκ, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  -- hinv: the accepted inverse package at the identical formula clauses
  have hinv := Input2MeridianInverse459.meridian_inverse_package A A' Ainv Ainv'
    hAeq hAdeq hAinveq hAinv'eq
  -- complex homogeneity of B, transported through hBform (bpackage proof pattern)
  have hBsmul : ∀ (b : ℝ) (c : ℂ) (φ : CValue), B b (c • φ) = c • B b φ := by
    intro b c φ
    rw [hBform, hBform, hgsmul, smul_comm κ c, ← smul_sub]
    simp only [KWLeibSmul359.principal_smul,
      Input2AngularFullActionLinearity336.complexPot_smul,
      Input2ChargeOnePotentialClifford269.model_radialGamma_smul]
    simp only [smul_add, smul_neg, smul_sub, smul_comm _ c]
  -- hB2: diagonal defect (meridian_hb_literal) then polarization (coeffpair pattern)
  have hdiag : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x : CValue,
      ⟪B b x, x⟫_ℂ - ⟪x, B b x⟫_ℂ = -⟪x, A' b x⟫_ℂ := by
    intro b hb φ
    have hp : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
    let x0 : Euc3 := (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
    have hx0 : x0 0 = Real.sqrt (1 - b ^ 2) := rfl
    have hx1 : x0 1 = 0 := rfl
    have hx2 : x0 2 = b := rfl
    have hcoords : (fun j => x0 j) = ![Real.sqrt (1 - b ^ 2), 0, b] := rfl
    have hpos : 0 < x0 0 := by rw [hx0]; exact Real.sqrt_pos.mpr hp
    have hunit : x0 0 ^ 2 + x0 2 ^ 2 = 1 := by
      rw [hx0, hx2, Real.sq_sqrt hp.le]; ring
    have H := Input2MeridianHB453.meridian_hb_literal
      D' hD' Ag hAg gc hgc hgskew
      (Input2ComplexPotSymmetric453.model_term_symmetric) κ hconj x0 hpos hunit φ
    rw [hBform, hAdeq]
    simpa only [hx0, hx1, hx2, hcoords, ContinuousLinearMap.smul_apply] using H
  have hB2 : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : CValue,
      ⟪B b x, y⟫_ℂ - ⟪x, B b y⟫_ℂ = ⟪A' b x, y⟫_ℂ := by
    intro b hb
    apply Input2Polarization454.twovector_of_diagonal (B b) (A' b)
    · intro x y; exact map_add (B b) x y
    · exact hBsmul b
    · intro x y; exact map_add (A' b) x y
    · intro c x
      rw [hAdeq]
      change (b / Real.sqrt (1 - b ^ 2)) •
        KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 (c • x)) =
        c • ((b / Real.sqrt (1 - b ^ 2)) •
        KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 x))
      rw [KWLeibSmul359.principal_smul, KWLeibSmul359.principal_smul]
      exact smul_comm _ _ _
    · intro x y
      rw [hAdeq]
      exact Input2MeridianAb443.smul_T_skew _ x y
    · exact hdiag b hb
  -- hMex: continuity of B (bcont + param decomposition), of A', then mcont at μ = I
  have hBc : ContinuousOn B (Set.Ioo (0 : ℝ) 1) :=
    Input2MeridianBContinuous458.meridian_B_continuousOn gc κ
      Input2ComplexPotDecomp458.complexPot_param_decomposition B hBform
  have hA'c : ContinuousOn A' (Set.Ioo (0 : ℝ) 1) := by
    rw [show A' = fun b => (b / Real.sqrt (1 - b ^ 2)) •
      ((Input2MovingGamma270.principalCLM 0).comp
        (Input2MovingGamma270.principalCLM 2)) from funext hAdeq]
    apply ContinuousOn.smul _ continuousOn_const
    apply ContinuousOn.div continuousOn_id
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
    intro b hb
    change Real.sqrt (1 - b ^ 2) ≠ 0
    have hp : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
    exact ne_of_gt (Real.sqrt_pos.2 hp)
  have hMex := Input2MeridianMContinuous459.meridian_M_continuous B A' Ainv Complex.I
    hBc hA'c hAinveq
  exact ⟨hinv, hB2, hMex⟩

end Input2CoeffPackage522

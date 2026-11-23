import Input2MeridianStrongProfile467
import Input2LiteralHshell478
import Input2EquatorHelLiteral477
import Input2ProfileConseq499
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace Topology
open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra

namespace Input2HtypeZero504

noncomputable def ψw (x : ℝ) : ℝ := Real.smoothTransition (2 * x - 1)

private theorem cutoff_smooth : ContDiff ℝ 1 ψw :=
  (Real.smoothTransition.contDiff (n := 1)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem cutoff_zero : ∀ x ≤ (1 / 2 : ℝ), ψw x = 0 :=
  fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem cutoff_one : ∀ x : ℝ, 1 ≤ x → ψw x = 1 :=
  fun x hx => Real.smoothTransition.one_of_one_le (by linarith)

private theorem cutoff_bound : ∃ L : ℝ, ∀ x, |deriv ψw x| ≤ L := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (1 / 2 : ℝ) 1)).exists_bound_of_continuousOn
    (cutoff_smooth.continuous_deriv le_rfl).continuousOn
  obtain ⟨h0, h1⟩ := Input2ProductCutoff428.deriv_vanish_off ψw cutoff_smooth cutoff_zero cutoff_one
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (1 / 2 : ℝ) 1
  · have h : |deriv ψw x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x hx
    exact h.trans (le_max_left _ _)
  · have hz : deriv ψw x = 0 := by
      by_cases hl : x ≤ 1 / 2
      · exact h0 x hl
      · exact h1 x (le_of_not_gt (fun hh => hx ⟨(le_of_not_ge hl), hh.le⟩))
    rw [hz, abs_zero]
    exact le_max_right _ _

theorem eq_zero_of_profile_pairing
    (x : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (v : ℝ → CValue) (hvm : StronglyMeasurable v)
    (hN : ∫⁻ n, ‖⇑x n‖ₑ ^ 2 ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ b in Set.Ioo (0 : ℝ) 1, ‖v b‖ₑ ^ 2)
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (hgadd : ∀ z w : CValue, gc (z + w) = gc z + gc w)
    (hgsmul : ∀ (c : ℂ) (z : CValue), gc (c • z) = c • gc z)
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
              (b⁻¹ + b) (b⁻¹) (Real.sqrt (1 - b ^ 2)) 0 φ) - φ)
    (hinv : ContinuousOn A (Set.Ioo (0 : ℝ) 1) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue, Ainv b (A b z) = z) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue, A b (Ainv b z) = z) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Ainv (Ainv' b) b) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue, Ainv' b z = -Ainv b (A' b (Ainv b z))))
    (hB2 : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : CValue,
      ⟪B b x, y⟫_ℂ - ⟪x, B b y⟫_ℂ = ⟪A' b x, y⟫_ℂ)
    (hMex : ∃ M : ℝ → CValue →L[ℝ] CValue,
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue,
        M b z = Complex.I • Ainv b z - B b (Ainv b z) + A' b (Ainv b z)) ∧
      ContinuousOn M (Set.Ioo (0 : ℝ) 1))
    (hpair : ∀ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ Set.Ioo (0 : ℝ) 1 → ∀ φ : CValue,
        ∫ b, ⟪(deriv ξ b) • A b φ + (ξ b) • B b φ, v b⟫_ℂ =
          ∫ b, ⟪(ξ b) • φ, Complex.I • v b⟫_ℂ) :
    x = 0 := by
  obtain ⟨hv, hL2⟩ := Input2ProfileConseq499.profile_L2 x v hvm hN
  obtain ⟨V, V', hVd, heq, hVv, hL2V⟩ :=
    Input2MeridianStrongProfile467.meridian_strong_profile gc κ Complex.I
      A A' Ainv Ainv' B hAeq hAdeq hAinveq hAinv'eq hBform hinv hB2 hMex v hv hL2 hpair
  obtain ⟨L, hL⟩ := cutoff_bound
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε0 : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hεlim : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hel := Input2EquatorHelLiteral477.equator_hel_literal gc hgadd hgsmul κ Complex.I
    A B hAeq hBform V V' hVd heq hL2V ψw cutoff_smooth cutoff_zero cutoff_one hL ε hε0 hεlim
  have h := Input2LiteralHshell478.literal_defect_zero D' hD' Ag hAg gc hgc κ k hκ
    A B hAeq hBform V V' Complex.I hVd heq hL2V (by simp)
    ψw cutoff_smooth cutoff_zero cutoff_one
    (fun t => Real.smoothTransition.nonneg _) (fun t => Real.smoothTransition.le_one _)
    hL ε hε0 hεlim hel
  have hvc : ContinuousOn V (Set.Ioo 0 1) := fun b hb => (hVd b hb).continuousAt.continuousWithinAt
  have hmeas : AEMeasurable (fun t => ENNReal.ofReal (‖V t‖ ^ 2))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((hvc.norm.pow 2).aemeasurable measurableSet_Ioo).ennreal_ofReal
  rw [lintegral_eq_zero_iff' hmeas] at h
  have hV0 : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), V t = 0 := by
    filter_upwards [h] with t ht
    have h1 : ‖V t‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp ht
    have h2 : ‖V t‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (V t)]) (norm_nonneg _)
    exact norm_eq_zero.mp h2
  exact Input2ProfileConseq499.eq_zero_of_profile x v hN V hVv hV0

end Input2HtypeZero504

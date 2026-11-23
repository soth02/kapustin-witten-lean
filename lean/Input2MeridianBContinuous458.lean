import Input2AngularFullActionLinearity336
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Continuity in `b` of the literal meridian coefficient `B` on the open interval `(0,1)`.
Statement unchanged from the frozen card STATEMENT.lean (planner unit input2/458/MERIDIAN-B-CONTINUOUS-LEAN).
`hdecomp` and `hBform` stay explicit hypotheses; no analytic premise is added.
Route: `continuousOn_clm_apply` (finite-dimensional real domain), rewrite `B b φ` by `hBform`,
then the single `complexPot` occurrence by `hdecomp`, distribute `radialGamma` with the accepted
`model_radialGamma_add/smul`, and close with continuity of the real scalars on `(0,1)`. -/

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946

namespace Input2MeridianBContinuous458

/-- At a fixed vector `z`, the radial contraction is continuous in a real parameter `b`
whenever each direction coordinate `n b j` is (definition `radialGamma`, 969 line 106). -/
theorem radialGamma_continuousOn (n : ℝ → Fin 3 → ℝ) (s : Set ℝ)
    (hn : ∀ j : Fin 3, ContinuousOn (fun b => n b j) s) (z : CValue) :
    ContinuousOn (fun b => Input2ActualRadialClifford268.radialGamma (n b) z) s := by
  unfold Input2ActualRadialClifford268.radialGamma
  apply continuousOn_finset_sum
  intro j _
  exact (Complex.continuous_ofReal.comp_continuousOn (hn j)).smul continuousOn_const

/-- Casting a continuous real scalar to `ℂ` keeps continuity. -/
theorem ofReal_continuousOn {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun b => ((f b : ℝ) : ℂ)) s :=
  Complex.continuous_ofReal.comp_continuousOn hf

/-- The meridian direction `![√(1-b²), 0, b]` is coordinatewise continuous. -/
theorem meridianDir_continuousOn (s : Set ℝ) (j : Fin 3) :
    ContinuousOn (fun b : ℝ => (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ) j) s := by
  fin_cases j
  · exact ((continuous_const.sub (continuous_pow 2)).sqrt).continuousOn
  · exact continuousOn_const
  · exact continuousOn_id

theorem meridian_B_continuousOn (gc : CValue → CValue) (κ : ℂ)
    (hdecomp : ∀ (n : Fin 3 → ℝ) (g2 h p q : ℝ) (z : CValue),
      Input2ChargeOnePotentialClifford269.complexPot n g2 h p q z =
        ((n 0 : ℝ) : ℂ) • Input2ChargeOnePotentialClifford269.complexPot
            (![1, 0, 0] : Fin 3 → ℝ) 0 0 0 0 z +
          ((n 1 : ℝ) : ℂ) • Input2ChargeOnePotentialClifford269.complexPot
            (![0, 1, 0] : Fin 3 → ℝ) 0 0 0 0 z +
          ((g2 : ℝ) : ℂ) • Input2ChargeOnePotentialClifford269.complexPot
            (![0, 0, 0] : Fin 3 → ℝ) 1 0 0 0 z +
          ((h * p : ℝ) : ℂ) • Input2ChargeOnePotentialClifford269.complexPot
            (![0, 0, 0] : Fin 3 → ℝ) 0 1 1 0 z +
          ((h * q : ℝ) : ℂ) • Input2ChargeOnePotentialClifford269.complexPot
            (![0, 0, 0] : Fin 3 → ℝ) 0 1 0 1 z)
    (B : ℝ → CValue →L[ℝ] CValue)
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
    ContinuousOn B (Set.Ioo (0 : ℝ) 1) := by
  rw [continuousOn_clm_apply]
  intro φ
  -- typed scalar positivity and continuity on the open interval
  have hsq : ContinuousOn (fun b : ℝ => Real.sqrt (1 - b ^ 2)) (Set.Ioo (0 : ℝ) 1) :=
    ((continuous_const.sub (continuous_pow 2)).sqrt).continuousOn
  have hsq0 : ∀ b ∈ Set.Ioo (0 : ℝ) 1, Real.sqrt (1 - b ^ 2) ≠ 0 := by
    intro b hb
    have h1 : (0 : ℝ) < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
    exact (Real.sqrt_pos.2 h1).ne'
  have hsqinv : ContinuousOn (fun b : ℝ => (Real.sqrt (1 - b ^ 2))⁻¹) (Set.Ioo (0 : ℝ) 1) :=
    hsq.inv₀ hsq0
  have hinv : ContinuousOn (fun b : ℝ => b⁻¹) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_inv₀.mono (fun b hb => (Set.mem_compl_singleton_iff.2 (ne_of_gt hb.1)))
  have hid : ContinuousOn (fun b : ℝ => b) (Set.Ioo (0 : ℝ) 1) := continuousOn_id
  have hRG : ∀ z : CValue, ContinuousOn (fun b : ℝ => Input2ActualRadialClifford268.radialGamma
      (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ) z) (Set.Ioo (0 : ℝ) 1) := fun z =>
    radialGamma_continuousOn (fun b : ℝ => (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)) _
      (meridianDir_continuousOn _) z
  -- pointwise expansion: `hBform`, then `hdecomp` at the single `complexPot`, then distribute
  have hG : (fun b : ℝ => B b φ) = fun b : ℝ =>
      -((((Real.sqrt (1 - b ^ 2))⁻¹ : ℝ) : ℂ) •
            (((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)) +
              ((b : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)))) -
        ((((![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ) 0 : ℝ) : ℂ) •
            Input2ActualRadialClifford268.radialGamma (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
              (Input2ChargeOnePotentialClifford269.complexPot (![1, 0, 0] : Fin 3 → ℝ) 0 0 0 0 φ) +
          (((![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ) 1 : ℝ) : ℂ) •
            Input2ActualRadialClifford268.radialGamma (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
              (Input2ChargeOnePotentialClifford269.complexPot (![0, 1, 0] : Fin 3 → ℝ) 0 0 0 0 φ) +
          ((b⁻¹ + b : ℝ) : ℂ) •
            Input2ActualRadialClifford268.radialGamma (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
              (Input2ChargeOnePotentialClifford269.complexPot (![0, 0, 0] : Fin 3 → ℝ) 1 0 0 0 φ) +
          ((b⁻¹ * Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) •
            Input2ActualRadialClifford268.radialGamma (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
              (Input2ChargeOnePotentialClifford269.complexPot (![0, 0, 0] : Fin 3 → ℝ) 0 1 1 0 φ) +
          ((b⁻¹ * 0 : ℝ) : ℂ) •
            Input2ActualRadialClifford268.radialGamma (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
              (Input2ChargeOnePotentialClifford269.complexPot (![0, 0, 0] : Fin 3 → ℝ) 0 1 0 1 φ)) -
        φ := by
    funext b
    rw [hBform b φ, hdecomp]
    simp only [Input2ChargeOnePotentialClifford269.model_radialGamma_add,
      Input2ChargeOnePotentialClifford269.model_radialGamma_smul]
  rw [hG]
  have hc : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ioo (0 : ℝ) 1) →
      ContinuousOn (fun b => ((f b : ℝ) : ℂ)) (Set.Ioo (0 : ℝ) 1) := fun hf => ofReal_continuousOn hf
  exact ((((hc hsqinv).smul (((hc hsq).smul continuousOn_const).add
      ((hc hid).smul continuousOn_const))).neg).sub
    (((((((hc (meridianDir_continuousOn _ 0)).smul (hRG _)).add
        ((hc (meridianDir_continuousOn _ 1)).smul (hRG _))).add
        ((hc (hinv.add hid)).smul (hRG _))).add
        ((hc (hinv.mul hsq)).smul (hRG _))).add
        ((hc (hinv.mul continuousOn_const)).smul (hRG _))))).sub continuousOn_const

end Input2MeridianBContinuous458

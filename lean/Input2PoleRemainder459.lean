import Input2AngularFullActionLinearity336
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946

namespace Input2PoleRemainder459

noncomputable def principalCLM (j : Fin 3) : CValue →L[ℂ] CValue :=
  LinearMap.toContinuousLinearMap
    { toFun := KWPairPrincipal314.principal j
      map_add' := KWLeibSmul359.principal_add j
      map_smul' := KWLeibSmul359.principal_smul j }

theorem principal_cont (j : Fin 3) {f : ℝ → CValue} {s : Set ℝ}
    (hf : ContinuousOn f s) :
    ContinuousOn (fun r => KWPairPrincipal314.principal j (f r)) s :=
  (principalCLM j).continuous.comp_continuousOn hf

theorem pole_remainder_bounded (gc : CValue → CValue) (κ μ : ℂ)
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
    (G : ℝ → CValue →L[ℝ] CValue)
    (hGform : ∀ (r : ℝ) (u : CValue), G r u =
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
            u))))
    {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ContinuousOn G (Set.Ioc (0 : ℝ) d) ∧
      ∃ K : ℝ, ∀ r ∈ Set.Ioc (0 : ℝ) d, ‖G r‖ ≤ K := by
  have hs : ContinuousOn (fun r : ℝ => Real.sqrt (1 - r ^ 2)) (Set.Icc 0 d) :=
    (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt
  have hspos : ∀ r ∈ Set.Icc (0 : ℝ) d, 0 < Real.sqrt (1 - r ^ 2) := by
    intro r hr
    apply Real.sqrt_pos.2
    nlinarith [hr.1, hr.2]
  have hi := hs.inv₀ (fun r hr => ne_of_gt (hspos r hr))
  have hc : ContinuousOn G (Set.Icc (0 : ℝ) d) := by
    rw [continuousOn_clm_apply]
    intro u
    have coeCont {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) d)) :
        ContinuousOn (fun r => (f r : ℂ)) (Set.Icc (0 : ℝ) d) :=
      Complex.continuous_ofReal.comp_continuousOn hf
    have hv : ContinuousOn (fun r : ℝ =>
        Input2ChargeOnePotentialClifford269.complexPot
          (![r, 0, Real.sqrt (1 - r ^ 2)] : Fin 3 → ℝ)
          ((Real.sqrt (1 - r ^ 2))⁻¹ + Real.sqrt (1 - r ^ 2))
          ((Real.sqrt (1 - r ^ 2))⁻¹) r 0 u) (Set.Icc 0 d) := by
      conv =>
        arg 1
        ext r
        rw [hdecomp]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ((((coeCont continuousOn_id).smul continuousOn_const).add
        (continuousOn_const.smul continuousOn_const)).add
        ((coeCont (hi.add hs)).smul continuousOn_const)).add
        ((coeCont (hi.mul continuousOn_id)).smul continuousOn_const) |>.add
        ((coeCont (hi.mul continuousOn_const)).smul continuousOn_const)
    have hg : ContinuousOn (fun r : ℝ =>
        Input2ActualRadialClifford268.radialGamma
          (![r, 0, Real.sqrt (1 - r ^ 2)] : Fin 3 → ℝ)
          (Input2ChargeOnePotentialClifford269.complexPot
            (![r, 0, Real.sqrt (1 - r ^ 2)] : Fin 3 → ℝ)
            ((Real.sqrt (1 - r ^ 2))⁻¹ + Real.sqrt (1 - r ^ 2))
            ((Real.sqrt (1 - r ^ 2))⁻¹) r 0 u)) (Set.Icc 0 d) := by
      unfold Input2ActualRadialClifford268.radialGamma
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      exact (((coeCont continuousOn_id).smul (principal_cont 0 hv)).add
        (continuousOn_const.smul (principal_cont 1 hv))).add
        ((coeCont hs).smul (principal_cont 2 hv))
    have he : (fun r => G r u) = _ := funext (fun r => hGform r u)
    rw [he]
    exact ((coeCont hi).smul (principal_cont 0 (principal_cont 2
      (((continuousOn_const.add continuousOn_const).add hg).add
        continuousOn_const)))).neg
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨hc.mono Set.Ioc_subset_Icc_self, K,
    fun r hr => hK r (Set.Ioc_subset_Icc_self hr)⟩

end Input2PoleRemainder459

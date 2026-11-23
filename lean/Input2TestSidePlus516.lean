import Input2TestProfiles505
import Input2SeparatedTestRep502
import Input2SeparatedTest433
import Input2MeridianBContinuous458
import Input2ComplexPotDecomp458
import Input2TypeKTest441
import FibreRotationSmooth1451

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra MeasureTheory
open scoped ContDiff BigOperators

namespace Input2TestSidePlus516

theorem chart_continuous : Continuous (fun p : ℝ × ℝ =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2,
        Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]) := by
  apply (PiLp.continuous_equiv_symm 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((continuous_const.sub (continuous_fst.pow 2)).sqrt).mul
      (Real.continuous_cos.comp continuous_snd)
  · exact ((continuous_const.sub (continuous_fst.pow 2)).sqrt).mul
      (Real.continuous_sin.comp continuous_snd)
  · exact continuous_fst

theorem twisted_continuous (m : ℤ) (W : ℝ → CValue →L[ℂ] CValue)
    (hW : Continuous W) (f : Euc3 → CValue) (hf : Continuous f) :
    Continuous (fun p : ℝ × ℝ =>
      Complex.exp ((m : ℂ) * (p.2 : ℂ) * Complex.I) •
        W (-p.2) (f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2,
            Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))) := by
  exact (Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
      continuous_const)).smul
    ((hW.comp continuous_snd.neg).clm_apply (hf.comp chart_continuous))

theorem test_side_plus (ξ τ : ℝ → ℝ) {δ : ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hξs : tsupport ξ ⊆ Set.Ioo 0 1)
    (hδ : 0 < δ) (hδξ : ∀ b ∈ tsupport ξ, δ ≤ 1 - b ^ 2)
    (hτ : ContDiff ℝ ∞ τ) (hτ0 : ∀ s : ℝ, s ≤ δ / 2 → τ s = 0)
    (hτ1 : ∀ s : ℝ, δ ≤ s → τ s = 1)
    (Dcs : ℝ → ℝ → Vec → Vec)
    (hDcs : ∀ (c s : ℝ) (v : Vec), Dcs c s v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGrcs : ∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
      Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
      Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)])
    (Wcs : ℝ → ℝ → CValue → CValue)
    (hWcs : ∀ (c s : ℝ) (z : CValue), Wcs c s z = KWPairPrincipal314.complexify
      (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z)))
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (k : ℕ) (φ : CValue) (G : Euc3 → CValue)
    (hG : ∀ y : Euc3, G y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) +
          Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        Wcs (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ)
    (κ : ℂ) (hκ : κ = -((k : ℂ) * Complex.I))
    (A B : ℝ → CValue →L[ℝ] CValue)
    (hAeq : ∀ b : ℝ, A b = (-(Real.sqrt (1 - b ^ 2))) •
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
    (W : ℝ → CValue →L[ℂ] CValue)
    (hW0 : W 0 = ContinuousLinearMap.id ℂ CValue)
    (hWadd : ∀ s t : ℝ, W (s + t) = (W s).comp (W t))
    (hW : ∀ (θ : ℝ) (z : CValue), W θ z = Wcs (Real.cos θ) (Real.sin θ) z)
    (hWc : Continuous W)
    (C : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (L : C →ₗ[ℂ] C)
    (hLeval : ∀ (f : Euc3 → CValue),
      (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) →
      ∀ (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
          ((volume : Measure Euc3).toSphere.restrict
            {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
        (ho : MemLp (fun n : Sphere3 =>
          (∑ j : Fin 3,
            Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
              (fderiv ℝ f (n : Euc3)
                ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
              (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
              ((n : Euc3) 1) (f (n : Euc3))) - f (n : Euc3)) 2
          ((volume : Measure Euc3).toSphere.restrict
            {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})),
        ∃ hx : hi.toLp (fun n : Sphere3 => f (n : Euc3)) ∈ C,
          (L ⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hx⟩ :
            Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) =
          ho.toLp (fun n : Sphere3 =>
            (∑ j : Fin 3,
              Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
                (fderiv ℝ f (n : Euc3)
                  ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
            Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
              (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
                (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
                ((n : Euc3) 1) (f (n : Euc3))) - f (n : Euc3))) :
    ∃ (w : C) (Yt : Euc3 → CValue),
      StronglyMeasurable (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) ∧
      StronglyMeasurable Yt ∧
      (fun n : Sphere3 =>
          (τ ((n : Euc3) 0 ^ 2 + (n : Euc3) 1 ^ 2) * ξ ((n : Euc3) 2)) • G (n : Euc3))
        =ᵐ[(volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}]
        ⇑(w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) ∧
      (fun n : Sphere3 => Yt (n : Euc3))
        =ᵐ[(volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}]
        ⇑(L w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) ∧
      StronglyMeasurable (fun p : ℝ × ℝ =>
        Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I) •
          W (-p.2) ((fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
              ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))) ∧
      StronglyMeasurable (fun p : ℝ × ℝ =>
        Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I) •
          W (-p.2) (Yt ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
            ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))) ∧
      AEStronglyMeasurable (fun b : ℝ => ξ b • φ)
        ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) ∧
      AEStronglyMeasurable (fun b : ℝ => deriv ξ b • A b φ + ξ b • B b φ)
        ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
        Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
          W (-θ) ((fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
              ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) =
          ξ b • φ) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
        Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
          W (-θ) (Yt ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
            ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) =
          deriv ξ b • A b φ + ξ b • B b φ) := by
  have hGs : ContDiffOn ℝ ∞ G {x : Euc3 | 0 < x 0 ^ 2 + x 1 ^ 2} := by
    rw [funext hG]
    exact (Input2TypeKTest441.typek_test_contDiffOn Wcs
      (Input2TypeKTest441.fibre_rotation_contDiff Dcs hDcs Grcs hGrcs Wcs hWcs) k φ).2
  obtain ⟨w, Yt, hYt, hu, hY, hYeq⟩ :=
    Input2SeparatedTestRep502.separated_test_rep ξ τ G hξ hξs hδ hδξ hτ hτ0 hτ1 hGs C L hLeval
  have hus := (Input2SeparatedTest433.separated_test_admissible
    ξ τ G hξ hξs hδ hδξ hτ hτ0 hτ1 hGs).1.1
  have hAc : Continuous A := by
    have he : A = fun b => (-(Real.sqrt (1 - b ^ 2))) •
        ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)) :=
      funext hAeq
    rw [he]
    exact ((continuous_const.sub (continuous_id.pow 2)).sqrt).neg.smul continuous_const
  have hBc := Input2MeridianBContinuous458.meridian_B_continuousOn gc κ
    Input2ComplexPotDecomp458.complexPot_param_decomposition B hBform
  have hprofilec : ContinuousOn (fun b => deriv ξ b • A b φ + ξ b • B b φ)
      (Set.Ioo (0 : ℝ) 1) :=
    (((hξ.continuous_deriv (by simp)).continuousOn).smul
      (hAc.continuousOn.clm_apply continuousOn_const)).add
      (hξ.continuous.continuousOn.smul (hBc.clm_apply continuousOn_const))
  refine ⟨w, Yt, hus.continuous.stronglyMeasurable, hYt.continuous.stronglyMeasurable,
    hu, hY, (twisted_continuous (-(k : ℤ)) W hWc _ hus.continuous).stronglyMeasurable,
    (twisted_continuous (-(k : ℤ)) W hWc Yt hYt.continuous).stronglyMeasurable,
    (hξ.continuous.smul continuous_const).stronglyMeasurable.aestronglyMeasurable,
    hprofilec.aestronglyMeasurable measurableSet_Ioo, ?_, ?_⟩
  · intro b hb θ
    exact (Input2TestProfiles505.test_profiles_plus ξ τ hξ hξs hδ hδξ hτ hτ0 hτ1
      Dcs hDcs Grcs hGrcs Wcs hWcs D' hD' Ag hAg gc hgc k φ G hG κ hκ
      A B hAeq hBform W hW0 hWadd hW b θ hb _ rfl rfl rfl).2.2.1
  · intro b hb θ
    let p : Euc3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b]
    have hp := Input2TestProfiles505.test_profiles_plus ξ τ hξ hξs hδ hδξ hτ hτ0 hτ1
      Dcs hDcs Grcs hGrcs Wcs hWcs D' hD' Ag hAg gc hgc k φ G hG κ hκ
      A B hAeq hBform W hW0 hWadd hW b θ hb p rfl rfl rfl
    rw [hYeq ⟨p, hp.1⟩ hp.2.1]
    exact hp.2.2.2


end Input2TestSidePlus516

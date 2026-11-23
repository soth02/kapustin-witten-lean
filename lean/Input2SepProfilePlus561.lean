import Input2SepFamilyPlus556
import Input2BasisDecomp558
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra MeasureTheory
open scoped ContDiff BigOperators

namespace Input2SepProfilePlus561

/-- Cutoff facts for `τ s := smoothTransition (2 s / δ - 1)` (pattern of
`Input2HpairCutoff492.cutoff_exists`, src:29-41, inlined). -/
theorem cutoff_tau {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (2 * s / δ - 1)) ∧
    (∀ s : ℝ, s ≤ δ / 2 → Real.smoothTransition (2 * s / δ - 1) = 0) ∧
    (∀ s : ℝ, δ ≤ s → Real.smoothTransition (2 * s / δ - 1) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const)
  · intro s hs
    apply Real.smoothTransition.zero_of_nonpos
    have hs' : 2 * s ≤ δ := by linarith
    have hd : 2 * s / δ ≤ 1 := (div_le_one hδ).2 hs'
    linarith
  · intro s hs
    apply Real.smoothTransition.one_of_one_le
    have hd : 2 ≤ 2 * s / δ := (le_div_iff₀ hδ).2 (by linarith)
    linarith

/-- The family hypotheses of `sep_family_plus` for the real coordinate functions of `v`
(from `Input2BasisDecomp558.basis_decomp`, conjunct 1). -/
theorem coeff_facts (v : ℝ → CValue) (hv : ContDiff ℝ ∞ v)
    (hvs : tsupport v ⊆ Set.Ioo 0 1) {δ : ℝ} (hδv : ∀ b ∈ tsupport v, δ ≤ 1 - b ^ 2) :
    (∀ i : (Fin 8 × Fin 3) × Bool,
      ContDiff ℝ ∞ (fun b : ℝ => if i.2 then (v b i.1).im else (v b i.1).re)) ∧
    (∀ i : (Fin 8 × Fin 3) × Bool,
      tsupport (fun b : ℝ => if i.2 then (v b i.1).im else (v b i.1).re) ⊆ Set.Ioo 0 1) ∧
    (∀ i : (Fin 8 × Fin 3) × Bool,
      ∀ b ∈ tsupport (fun b : ℝ => if i.2 then (v b i.1).im else (v b i.1).re),
        δ ≤ 1 - b ^ 2) := by
  have hcoef := (Input2BasisDecomp558.basis_decomp v hv).1
  exact ⟨fun i => (hcoef i).1, fun i => (hcoef i).2.trans hvs,
    fun i b hb => hδv b ((hcoef i).2 hb)⟩

/-- Field profile identity at `CValue` (`basis_decomp`, conjunct 2). -/
theorem profile_x (v : ℝ → CValue) (hv : ContDiff ℝ ∞ v) (b : ℝ) :
    ∑ i : (Fin 8 × Fin 3) × Bool,
      (if i.2 then (v b i.1).im else (v b i.1).re) •
        ((if i.2 then EuclideanSpace.single i.1 Complex.I
          else EuclideanSpace.single i.1 (1 : ℂ)) : CValue) = v b := by
  have h := (Input2BasisDecomp558.basis_decomp v hv).2.1 b
  exact h

/-- Image profile identity at `CValue` (`basis_decomp`, conjunct 4). -/
theorem profile_y (v : ℝ → CValue) (hv : ContDiff ℝ ∞ v)
    (A B : ℝ → CValue →L[ℝ] CValue) (b : ℝ) :
    ∑ i : (Fin 8 × Fin 3) × Bool,
      (deriv (fun b' : ℝ => if i.2 then (v b' i.1).im else (v b' i.1).re) b •
          A b ((if i.2 then EuclideanSpace.single i.1 Complex.I
            else EuclideanSpace.single i.1 (1 : ℂ)) : CValue) +
        (if i.2 then (v b i.1).im else (v b i.1).re) •
          B b ((if i.2 then EuclideanSpace.single i.1 Complex.I
            else EuclideanSpace.single i.1 (1 : ℂ)) : CValue)) =
      A b (deriv v b) + B b (v b) := by
  have h := (Input2BasisDecomp558.basis_decomp v hv).2.2.2 A B b
  exact h

set_option maxHeartbeats 800000 in
theorem sep_profile_plus (v : ℝ → CValue) (hv : ContDiff ℝ ∞ v)
    (hvs : tsupport v ⊆ Set.Ioo 0 1) {δ : ℝ} (hδ : 0 < δ)
    (hδv : ∀ b ∈ tsupport v, δ ≤ 1 - b ^ 2)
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
    (k : ℕ)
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
    ∃ (w : C) (Xt Yt : Euc3 → CValue),
      StronglyMeasurable Xt ∧ StronglyMeasurable Yt ∧
      (fun n : Sphere3 => Xt (n : Euc3))
        =ᵐ[(volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}]
        ⇑(w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) ∧
      (fun n : Sphere3 => Yt (n : Euc3))
        =ᵐ[(volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}]
        ⇑(L w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
        Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
          W (-θ) (Xt ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
            ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) =
          v b) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
        Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
          W (-θ) (Yt ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
            ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) =
          A b (deriv v b) + B b (v b)) := by
  obtain ⟨hτ, hτ0, hτ1⟩ := cutoff_tau hδ
  obtain ⟨hξ, hξs, hδξ⟩ := coeff_facts v hv hvs hδv
  obtain ⟨w, Yt, hSM, hSMY, hae, haeY, hprof, hprofY⟩ :=
    Input2SepFamilyPlus556.sep_family_plus
      (fun (i : (Fin 8 × Fin 3) × Bool) (b : ℝ) => if i.2 then (v b i.1).im else (v b i.1).re)
      (fun s : ℝ => Real.smoothTransition (2 * s / δ - 1)) hξ hξs hδ hδξ hτ hτ0 hτ1
      Dcs hDcs Grcs hGrcs Wcs hWcs D' hD' Ag hAg gc hgc k
      (fun i : (Fin 8 × Fin 3) × Bool =>
        ((if i.2 then EuclideanSpace.single i.1 Complex.I
          else EuclideanSpace.single i.1 (1 : ℂ)) : CValue))
      (fun (i : (Fin 8 × Fin 3) × Bool) (y : Euc3) =>
        ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) +
            Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
          Wcs (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
            ((if i.2 then EuclideanSpace.single i.1 Complex.I
              else EuclideanSpace.single i.1 (1 : ℂ)) : CValue))
      (fun _ _ => rfl) κ hκ A B hAeq hBform W hW0 hWadd hW hWc C L hLeval
  have hX := profile_x v hv
  have hY := profile_y v hv A B
  refine ⟨w, _, Yt, hSM, hSMY, hae, haeY, ?_, ?_⟩
  · intro b hb θ
    exact (hprof b hb θ).trans (hX b)
  · intro b hb θ
    exact (hprofY b hb θ).trans (hY b)

end Input2SepProfilePlus561

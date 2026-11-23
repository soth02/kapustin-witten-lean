import Input2TestSideMinus516

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra MeasureTheory
open scoped ContDiff BigOperators

namespace Input2SepFamilyMinus555

/-- Finite-sum coercion glue for `Lp` (absent from the pinned Mathlib as `Lp.coeFn_sum`),
proved over an abstract normed group and instantiated below. -/
theorem lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ENNReal} {μ : Measure α} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, ⇑(f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty]
    exact Lp.coeFn_zero E p μ
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Lp.coeFn_add _ _).trans (Filter.EventuallyEq.rfl.add ih)

/-- Termwise a.e. representatives of a finite family of `Lp` elements sum to an a.e.
representative of their sum. -/
theorem ae_finset_sum_lp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ENNReal} {μ : Measure α} {ι : Type*} [Fintype ι]
    (F : ι → α → E) (v : ι → Lp E p μ) (h : ∀ i, F i =ᵐ[μ] ⇑(v i)) :
    (fun x => ∑ i, F i x) =ᵐ[μ] ⇑(∑ i, v i) := by
  filter_upwards [(Filter.eventually_all (p := fun i x => F i x = v i x)).2 h,
    lp_coeFn_finset_sum Finset.univ v] with x hx hs
  rw [hs, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => hx i)

theorem sep_family_minus {ι : Type} [Fintype ι] (ξ : ι → ℝ → ℝ) (τ : ℝ → ℝ) {δ : ℝ}
    (hξ : ∀ i, ContDiff ℝ ∞ (ξ i)) (hξs : ∀ i, tsupport (ξ i) ⊆ Set.Ioo 0 1)
    (hδ : 0 < δ) (hδξ : ∀ i, ∀ b ∈ tsupport (ξ i), δ ≤ 1 - b ^ 2)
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
    (k : ℕ) (φ : ι → CValue) (G : ι → Euc3 → CValue)
    (hG : ∀ (i : ι) (y : Euc3), G i y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) -
          Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        Wcs (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (φ i))
    (κ : ℂ) (hκ : κ = (k : ℂ) * Complex.I)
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
      StronglyMeasurable (fun y : Euc3 => ∑ i, (τ (y 0 ^ 2 + y 1 ^ 2) * ξ i (y 2)) • G i y) ∧
      StronglyMeasurable Yt ∧
      (fun n : Sphere3 =>
          ∑ i, (τ ((n : Euc3) 0 ^ 2 + (n : Euc3) 1 ^ 2) * ξ i ((n : Euc3) 2)) • G i (n : Euc3))
        =ᵐ[(volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}]
        ⇑(w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) ∧
      (fun n : Sphere3 => Yt (n : Euc3))
        =ᵐ[(volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}]
        ⇑(L w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
        Complex.exp (((k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
          W (-θ) ((fun y : Euc3 => ∑ i, (τ (y 0 ^ 2 + y 1 ^ 2) * ξ i (y 2)) • G i y)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
              ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) =
          ∑ i, ξ i b • φ i) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
        Complex.exp (((k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
          W (-θ) (Yt ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
            ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) =
          ∑ i, (deriv (ξ i) b • A b (φ i) + ξ i b • B b (φ i))) := by
  have hall := fun i : ι => Input2TestSideMinus516.test_side_minus (ξ i) τ (hξ i) (hξs i) hδ
    (hδξ i) hτ hτ0 hτ1 Dcs hDcs Grcs hGrcs Wcs hWcs D' hD' Ag hAg gc hgc k (φ i) (G i) (hG i)
    κ hκ A B hAeq hBform W hW0 hWadd hW hWc C L hLeval
  choose w Yt hF hY hae hLae h5 h6 h7 h8 hprof hprofY using hall
  refine ⟨∑ i, w i, fun y => ∑ i, Yt i y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.stronglyMeasurable_sum Finset.univ (fun i _ => hF i)
  · exact Finset.stronglyMeasurable_sum Finset.univ (fun i _ => hY i)
  · rw [Submodule.coe_sum]
    exact ae_finset_sum_lp _ _ hae
  · rw [map_sum, Submodule.coe_sum]
    exact ae_finset_sum_lp (fun i (n : Sphere3) => Yt i (n : Euc3)) _ hLae
  · intro b hb θ
    beta_reduce
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => hprof i b hb θ)
  · intro b hb θ
    beta_reduce
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => hprofY i b hb θ)

end Input2SepFamilyMinus555

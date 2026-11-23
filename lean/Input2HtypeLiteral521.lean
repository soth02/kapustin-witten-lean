import Input2RepresentedSymmetric516
import Input2LiteralDatumFields515
import Input2CircleDatumHc478
import CircleAction
import CirclePairing1416
import Input2TestSideMinus516
import Input2HpairCore504
import Input2HpairAdmissionConsumer1507
import Input2HtypeZero504
import Input2ProfilePackage505
import Input2HchartMap491
import Input2MeridianBPackage454
import Input2CoeffPackage522

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269 MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace

namespace Input2HtypeLiteral521

/-- A strongly measurable ambient representative of an `L²` class on the open upper hemisphere:
take the strongly measurable modification on the sphere and extend it by zero off the sphere. -/
theorem ambient_rep
    (x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) :
    ∃ Xt : Euc3 → CValue, StronglyMeasurable Xt ∧
      (fun n : Sphere3 => Xt (n : Euc3)) =ᵐ[(volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}] ⇑x := by
  have hx := Lp.aestronglyMeasurable x
  have hg : StronglyMeasurable (hx.mk _) := hx.stronglyMeasurable_mk
  have hemb : MeasurableEmbedding (Subtype.val : Sphere3 → Euc3) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  refine ⟨Function.extend Subtype.val (hx.mk _) 0, ?_, ?_⟩
  · exact hemb.stronglyMeasurable_extend hg stronglyMeasurable_const
  · have h1 : (fun n : Sphere3 => Function.extend Subtype.val (hx.mk _) 0 (n : Euc3)) = hx.mk _ := by
      funext n
      exact Subtype.val_injective.extend_apply _ _ n
    rw [h1]
    exact hx.ae_eq_mk.symm

/-- Pointwise reconstruction on `(0,1) × ℝ` gives the nested a.e. form used by the pairing suppliers. -/
theorem rec_of_pointwise (H : ℝ × ℝ → CValue) (f : ℝ → CValue)
    (h : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ, H (b, θ) = f b) :
    ∀ᵐ b ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), ∀ᵐ θ ∂(volume : Measure ℝ),
      H (b, θ) = f b :=
  (ae_restrict_mem measurableSet_Ioo).mono fun b hb =>
    Filter.Eventually.of_forall fun θ => h b hb θ


/-- The test side: every separated minus test pairs with the profile `v` as the `+i` deficiency
pairing requires (assembled from `test_side_minus` and `hpair_core`). -/
theorem test_pairing
    (C : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (B : C →ₗ[ℂ] C)
    (hBeval : ∀ (f : Euc3 → CValue),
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
          (B ⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hx⟩ :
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
                ((n : Euc3) 1) (f (n : Euc3))) - f (n : Euc3)))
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
    (D : KWCircle.Datum (F := CValue) ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hW : ∀ (s : ℝ) (z : CValue), D.W s z = Wcs (Real.cos s) (Real.sin s) z)
    (hWc : Continuous D.W)
    (k : ℕ)
    (x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hx : CirclePairing1416.Pairing C B x (Complex.I • x))
    (Xt : Euc3 → CValue) (hXt : StronglyMeasurable Xt)
    (hXtx : (fun n : Sphere3 => Xt (n : Euc3)) =ᵐ[(volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}] ⇑x)
    (hHxm : StronglyMeasurable (fun p : ℝ × ℝ => CirclePairing1416.phase (k : ℤ) p.2 • D.W (-p.2)
        (Xt ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))))
    (v : ℝ → CValue) (hvm : StronglyMeasurable v)
    (hrecx : ∀ᵐ b ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), ∀ᵐ θ ∂(volume : Measure ℝ),
      CirclePairing1416.phase (k : ℤ) θ • D.W (-θ)
        (Xt ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) = v b)
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (κ : ℂ) (hκN : κ = (k : ℂ) * Complex.I)
    (A Bf : ℝ → CValue →L[ℝ] CValue)
    (hAeq : ∀ b : ℝ, A b = (-(Real.sqrt (1 - b ^ 2))) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hBform : ∀ (b : ℝ) (φ : CValue), Bf b φ =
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
    ∀ (ξ τ : ℝ → ℝ) (δ : ℝ), ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
    tsupport ξ ⊆ Set.Ioo (0 : ℝ) 1 → 0 < δ → (∀ b ∈ tsupport ξ, δ ≤ 1 - b ^ 2) →
    ContDiff ℝ ∞ τ → (∀ s : ℝ, s ≤ δ / 2 → τ s = 0) → (∀ s : ℝ, δ ≤ s → τ s = 1) →
    ∀ φ : CValue,
      ∫ b in Set.Ioo (0 : ℝ) 1, ⟪(deriv ξ b) • A b φ + (ξ b) • Bf b φ, v b⟫_ℂ =
        ∫ b in Set.Ioo (0 : ℝ) 1, ⟪(ξ b) • φ, Complex.I • v b⟫_ℂ := by
  intro ξ τ δ hξ _hξc hξs hδ hδξ hτ hτ0 hτ1 φ
  obtain ⟨G, hG⟩ : ∃ G : Euc3 → CValue, ∀ y : Euc3, G y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) -
          Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        Wcs (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨w, Yt, hFtm, hYtm, hFtw, hYtw, hHFm, hHYm, hf, hg, hptF, hptY⟩ :=
    Input2TestSideMinus516.test_side_minus ξ τ hξ hξs hδ hδξ hτ hτ0 hτ1 Dcs hDcs Grcs hGrcs
      Wcs hWcs D' hD' Ag hAg gc hgc k φ G hG κ hκN A Bf hAeq hBform D.W D.W_zero D.W_add hW
      hWc C B hBeval
  exact Input2HpairCore504.hpair_core Input2HchartMap491.hchart_map D.W D.W_norm (k : ℤ) C B x hx w
    (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) Yt Xt hFtm hYtm hXt hFtw hYtw hXtx
    (fun p : ℝ × ℝ => CirclePairing1416.phase (k : ℤ) p.2 • D.W (-p.2)
      ((fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y)
        ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])))
    (fun p : ℝ × ℝ => CirclePairing1416.phase (k : ℤ) p.2 • D.W (-p.2)
      (Yt ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])))
    (fun p : ℝ × ℝ => CirclePairing1416.phase (k : ℤ) p.2 • D.W (-p.2)
      (Xt ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])))
    hHFm hHYm hHxm (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun b => ξ b • φ) (fun b => deriv ξ b • A b φ + ξ b • Bf b φ) v hf hg
    hvm.aestronglyMeasurable
    (rec_of_pointwise
        (fun p : ℝ × ℝ => CirclePairing1416.phase (k : ℤ) p.2 • D.W (-p.2)
          ((fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
              ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])))
        (fun b => ξ b • φ) hptF)
    (rec_of_pointwise
        (fun p : ℝ × ℝ => CirclePairing1416.phase (k : ℤ) p.2 • D.W (-p.2)
          (Yt ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
            ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])))
        (fun b => deriv ξ b • A b φ + ξ b • Bf b φ) hptY) hrecx

theorem htype_nonneg
    (C : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (hC : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      x ∈ C ↔ ∃ f : Euc3 → CValue,
        (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) ∧
        ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
            ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
          hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x)
    (B : C →ₗ[ℂ] C)
    (hBeval : ∀ (f : Euc3 → CValue),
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
          (B ⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hx⟩ :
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
                ((n : Euc3) 1) (f (n : Euc3))) - f (n : Euc3)))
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
    (D : KWCircle.Datum (F := CValue) ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hrho : ∀ (s : ℝ) (n : Sphere3), ((D.rho s n : Sphere3) : Euc3) =
      (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.cos s * (n : Euc3) 0 + Real.sin s * (n : Euc3) 1,
          -(Real.sin s * (n : Euc3) 0) + Real.cos s * (n : Euc3) 1, (n : Euc3) 2])
    (hW : ∀ (s : ℝ) (z : CValue), D.W s z = Wcs (Real.cos s) (Real.sin s) z)
    (k : ℕ)
    (x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hx : CirclePairing1416.Pairing C B x (Complex.I • x))
    (htk : ∀ t : ℝ, D.U t x = CirclePairing1416.phase (k : ℤ) t • x) :
    x = 0 := by
  -- literal circle fields: `D.W` agrees with the continuous literal family
  obtain ⟨_rhoc, W', _hc, _hm, _h0, _hadd, _hper, _hcoord, hW', _hn, _hWz, _hWa, _hWp, hW'c⟩ :=
    Input2LiteralDatumFields515.literal_datum_fields Dcs hDcs Grcs hGrcs Wcs hWcs
  have hDW : D.W = W' := by
    funext s
    exact ContinuousLinearMap.ext fun z => by rw [hW s z, hW' s z]
  have hWc : Continuous D.W := by
    rw [hDW]
    exact hW'c
  have hmap := Input2HchartMap491.hchart_map
  -- x side: ambient representative, twisted profile, profile and norm identity
  obtain ⟨Xt, hXt, hXtx⟩ := ambient_rep x
  obtain ⟨hHxm, v, hvm, hrecx, hN⟩ :=
    Input2ProfilePackage505.profile_package D hWc hrho hmap (k : ℤ) x htk Xt hXt hXtx
      (fun p : ℝ × ℝ => CirclePairing1416.phase (k : ℤ) p.2 • D.W (-p.2)
        (Xt ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])))
      (fun _ => rfl)
  -- the literal generator and coefficient families
  obtain ⟨D', hD'⟩ : ∃ D' : Vec → Vec, ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1] :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Ag, hAg⟩ : ∃ Ag : (Fin 8 → Vec) → (Fin 8 → Vec), ∀ w : Fin 8 → Vec,
      Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
        D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)] :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨gc, hgc⟩ : ∃ gc : CValue → CValue, ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨hgadd, hgsmul⟩ := Input2CoeffPackage522.gc_linear D' hD' Ag hAg gc hgc
  obtain ⟨κ, hκN⟩ : ∃ κ : ℂ, κ = (k : ℂ) * Complex.I := ⟨_, rfl⟩
  have hκZ : κ = (((k : ℤ) : ℝ) : ℂ) * Complex.I := by
    rw [hκN]
    norm_cast
  obtain ⟨Bf, hBform, _hBsmul⟩ := Input2MeridianBPackage454.meridian_B_package gc hgadd hgsmul κ
  obtain ⟨A, hAeq⟩ : ∃ A : ℝ → CValue →L[ℝ] CValue, ∀ b : ℝ, A b = (-(Real.sqrt (1 - b ^ 2))) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨A', hAdeq⟩ : ∃ A' : ℝ → CValue →L[ℝ] CValue, ∀ b : ℝ, A' b = (b / Real.sqrt (1 - b ^ 2)) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Ainv, hAinveq⟩ : ∃ Ainv : ℝ → CValue →L[ℝ] CValue, ∀ b : ℝ,
      Ainv b = (Real.sqrt (1 - b ^ 2))⁻¹ •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Ainv', hAinv'eq⟩ : ∃ Ainv' : ℝ → CValue →L[ℝ] CValue, ∀ b : ℝ,
      Ainv' b = (b / Real.sqrt (1 - b ^ 2) ^ 3) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨hinv, hB2, hMex⟩ :=
    Input2CoeffPackage522.coeff_package D' hD' Ag hAg gc hgc κ (k : ℤ) hκZ A A' Ainv Ainv' Bf
      hAeq hAdeq hAinveq hAinv'eq hBform
  -- test side: every separated minus test pairs correctly against the profile
  have hI := test_pairing C B hBeval Dcs hDcs Grcs hGrcs Wcs hWcs D hW hWc k x hx Xt hXt hXtx hHxm v hvm
    hrecx D' hD' Ag hAg gc hgc κ hκN A Bf hAeq hBform
  have hpair := Input2HpairAdmissionConsumer1507.hpair_of_separated A Bf Complex.I v hI
  exact Input2HtypeZero504.eq_zero_of_profile_pairing x v hvm hN D' hD' Ag hAg gc hgc hgadd hgsmul
    κ (k : ℤ) hκZ A A' Ainv Ainv' Bf hAeq hAdeq hAinveq hAinv'eq hBform hinv hB2 hMex hpair

end Input2HtypeLiteral521

import Input2RepresentedSymmetric516
import Input2LiteralDatumFields515
import Input2CircleDatumHc478
import CircleAction
import CirclePairing1416
import Input2TestSidePlus516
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

namespace Input2HtypeLiteral521N

theorem htype_nonpos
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
    (htk : ∀ t : ℝ, D.U t x = CirclePairing1416.phase (-(k : ℤ)) t • x) :
    x = 0 := by
  classical
  obtain ⟨rhoc, W, hrc, hmp, hr0, hradd, hrper, hrcoord, hWeq, hWn,
    hW0, hWadd, hWper, hWc⟩ :=
    Input2LiteralDatumFields515.literal_datum_fields Dcs hDcs Grcs hGrcs Wcs hWcs
  have hDW : D.W = W := by
    funext s
    apply ContinuousLinearMap.ext
    intro z
    exact (hW s z).trans (hWeq s z).symm
  have hDWc : Continuous D.W := hDW.symm ▸ hWc
  obtain ⟨Xt, hXt, hext⟩ :=
    (MeasurableEmbedding.subtype_coe (Metric.isClosed_sphere.measurableSet :
      MeasurableSet (Metric.sphere (0 : Euc3) 1))).exists_stronglyMeasurable_extend
      (Lp.stronglyMeasurable x) (fun _ => inferInstance)
  have hXtx : (fun n : Sphere3 => Xt (n : Euc3)) =ᵐ[(volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}] ⇑x := by
    exact Filter.Eventually.of_forall (congrFun hext)
  let H : ℝ × ℝ → CValue := fun p => CirclePairing1416.phase (-(k : ℤ)) p.2 •
    D.W (-p.2) (Xt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2,
        Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))
  obtain ⟨hHm, v, hvm, hrec, hN⟩ := Input2ProfilePackage505.profile_package D hDWc
    hrho Input2HchartMap491.hchart_map (-(k : ℤ)) x htk Xt hXt hXtx H (fun _ => rfl)
  let D' : Vec → Vec := fun z => ![0, -2 * z 2, 2 * z 1]
  let Ag : (Fin 8 → Vec) → (Fin 8 → Vec) := fun w =>
    ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1, D' (w 3), D' (w 4),
      D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)]
  let gc : CValue → CValue := fun z => KWPairPrincipal314.complexify
    (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z))
  obtain ⟨hgadd, hgsmul⟩ := Input2CoeffPackage522.gc_linear D' (fun _ => rfl)
    Ag (fun _ => rfl) gc (fun _ => rfl)
  let κ : ℂ := -((k : ℂ) * Complex.I)
  have hκ : κ = (((-(k : ℤ) : ℤ) : ℝ) : ℂ) * Complex.I := by
    simp [κ]
  let T := (Input2MovingGamma270.principalCLM 0).comp
    (Input2MovingGamma270.principalCLM 2)
  let A : ℝ → CValue →L[ℝ] CValue := fun b => (-Real.sqrt (1 - b ^ 2)) • T
  let A' : ℝ → CValue →L[ℝ] CValue := fun b => (b / Real.sqrt (1 - b ^ 2)) • T
  let Ai : ℝ → CValue →L[ℝ] CValue := fun b => (Real.sqrt (1 - b ^ 2))⁻¹ • T
  let Ai' : ℝ → CValue →L[ℝ] CValue := fun b => (b / Real.sqrt (1 - b ^ 2) ^ 3) • T
  obtain ⟨BB, hBB, hBBsmul⟩ :=
    Input2MeridianBPackage454.meridian_B_package gc hgadd hgsmul κ
  obtain ⟨hinv, hB2, hMex⟩ := Input2CoeffPackage522.coeff_package D' (fun _ => rfl)
    Ag (fun _ => rfl) gc (fun _ => rfl) κ (-(k : ℤ)) hκ A A' Ai Ai' BB
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hBB
  apply Input2HtypeZero504.eq_zero_of_profile_pairing x v hvm hN D' (fun _ => rfl)
    Ag (fun _ => rfl) gc (fun _ => rfl) hgadd hgsmul κ (-(k : ℤ)) hκ
    A A' Ai Ai' BB (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hBB hinv hB2 hMex
  apply Input2HpairAdmissionConsumer1507.hpair_of_separated A BB Complex.I v
  intro ξ τ δ hξ hξc hξs hδ hδξ hτ hτ0 hτ1 φ
  let G : Euc3 → CValue := fun y =>
    ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) +
      Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
      Wcs (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
        (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ
  obtain ⟨w, Yt, hFt, hYt, hFtw, hYtw, hHFm, hHYm, hf, hg, hrecF, hrecY⟩ :=
    Input2TestSidePlus516.test_side_plus ξ τ hξ hξs hδ hδξ hτ hτ0 hτ1
      Dcs hDcs Grcs hGrcs Wcs hWcs D' (fun _ => rfl) Ag (fun _ => rfl)
      gc (fun _ => rfl) k φ G (fun _ => rfl) κ rfl A BB (fun _ => rfl) hBB
      D.W D.W_zero D.W_add hW hDWc C B hBeval
  apply Input2HpairCore504.hpair_core Input2HchartMap491.hchart_map D.W D.W_norm
    (-(k : ℤ)) C B x hx w _ Yt Xt hFt hYt hXt hFtw hYtw hXtx
    _ _ H hHFm hHYm hHm (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    _ _ v hf hg hvm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
    exact Filter.Eventually.of_forall (hrecF b hb)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
    exact Filter.Eventually.of_forall (hrecY b hb)
  · exact hrec


end Input2HtypeLiteral521N

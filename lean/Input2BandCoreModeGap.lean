import Input2BandRepresentedProfile
import Input2MeridianTestEnergy
import Input2LiteralCoreGap565
import Input2ProfileUnique565
import Input2TypeKProfile556
import Input2TypeKProfileB557
import Input2PerModeNormGap554
import Input2HchartMap491

set_option autoImplicit false
noncomputable section
open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra MeasureTheory
open scoped ContDiff BigOperators
namespace Input2BandTransfer

set_option maxHeartbeats 1600000 in
theorem band_mode_gap
    (C : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (_hC : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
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
    (C0 : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (hC0 : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      x ∈ C0 ↔ ∃ f : Euc3 → CValue,
        (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3) ∧ (n : Euc3) (2 : Fin 3) < 1}) ∧
        ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
            ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
          hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x)
    (hgap : ∀ (m : ℤ) (v : ℝ → CValue), ContDiff ℝ ∞ v → tsupport v ⊆ Set.Ioo (0:ℝ) 1 →
      Input2ConeComparison.Gap m v) :
    ∀ (k : ℤ) (w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) (_hw : w ∈ C0) (hwC : w ∈ C),
      (∀ t : ℝ, D.U t w = CirclePairing1416.phase k t • w) →
        (3 / 4 : ℝ) * ‖w‖ ≤ ‖(B ⟨w, hwC⟩ : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖ := by
  obtain ⟨_,W',_,_,_,_,_,_,hW',_,_,_,_,hW'c⟩ :=
    Input2LiteralDatumFields515.literal_datum_fields Dcs hDcs Grcs hGrcs Wcs hWcs
  have hDW : D.W = W' := by
    funext θ
    exact ContinuousLinearMap.ext fun z => by rw [hW θ z,hW' θ z]
  have hWc : Continuous D.W := hDW.symm ▸ hW'c
  intro m x hband hxC heigen
  obtain ⟨f,⟨hf,hfs⟩,hi,hix⟩ := (hC0 x).mp hband
  have hfx : (fun n : Sphere3 => f (n : Euc3)) =ᵐ[(volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n:Euc3) (2:Fin 3)}] ⇑x := by
    rw [← hix]
    exact hi.coeFn_toLp.symm
  have hpoint := Input2TypeKProfile556.typek_pointwise_profile D hWc hrho m x heigen f hf.continuous hfx
  obtain ⟨v,hv,hvs,⟨δ,hδ,hδv⟩,hvf⟩ := Input2TypeKProfileB557.typek_meridian_cutoff f hf hfs
  obtain ⟨w,X,Y,hX,hY,hx,hy,hvX,hvY⟩ := represented_profile v hv hvs hδ hδv
    Dcs hDcs Grcs hGrcs Wcs hWcs m D.W D.W_zero D.W_add hW hWc C B hBeval
  have eq := Input2ProfileUnique565.profile_unique Input2HchartMap491.hchart_map D.W hWc D.W_norm m
    (w : _) x X f hX hf.continuous.stronglyMeasurable hx hfx v hvX
    (fun b hb θ => (hpoint b hb θ).trans (hvf b hb).symm)
  have hg := Input2PerModeNormGap554.profile_norm_gap Input2HchartMap491.hchart_map D.W hWc D.W_norm m
    (w : _) (B w : _) X Y hX hY hx hy v _ hvX hvY (hgap m v hv hvs)
  have ew : w=⟨x,hxC⟩ := Subtype.ext eq
  rw [ew] at hg
  exact hg

end Input2BandTransfer

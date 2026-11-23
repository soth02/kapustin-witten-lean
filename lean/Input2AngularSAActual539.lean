import Input2AngularSALiteral538
import Input2LiteralDatumFields515
import Input2CircleDatumHc478

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269 MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace

namespace Input2AngularSAActual539

/-- Constructed circle datum (closed, no `C`/`B`): literal `Dcs`, `Grcs`, `Wcs` by `rfl`, and `D`
with `hrho`, `hW` from accepted datumfields-1510 `literal_datum_fields` and datumhc-1486
`datum_of_fields`. Binder text sliced from 538 src:115-131. -/
theorem constructed_datum :
    ∃ (Dcs : ℝ → ℝ → Vec → Vec)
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
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})),
      (∀ (s : ℝ) (n : Sphere3), ((D.rho s n : Sphere3) : Euc3) =
        (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.cos s * (n : Euc3) 0 + Real.sin s * (n : Euc3) 1,
            -(Real.sin s * (n : Euc3) 0) + Real.cos s * (n : Euc3) 1, (n : Euc3) 2]) ∧
      (∀ (s : ℝ) (z : CValue), D.W s z = Wcs (Real.cos s) (Real.sin s) z) := by
  obtain ⟨Dcs, hDcs⟩ : ∃ Dcs : ℝ → ℝ → Vec → Vec, ∀ (c s : ℝ) (v : Vec), Dcs c s v =
      ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2, (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2] :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Grcs, hGrcs⟩ : ∃ Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec),
      ∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
      Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
      Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)] :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Wcs, hWcs⟩ : ∃ Wcs : ℝ → ℝ → CValue → CValue, ∀ (c s : ℝ) (z : CValue),
      Wcs c s z = KWPairPrincipal314.complexify
        (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z)) :=
    ⟨_, fun _ _ _ => rfl⟩
  -- rhoc, W' and their fields: accepted datumfields-1510.
  obtain ⟨rhoc, W', hrc, hmp, h0, hadd, hper, hcoord, hWfield, hWn, hW0, hWadd, hWper, hWc⟩ :=
    Input2LiteralDatumFields515.literal_datum_fields Dcs hDcs Grcs hGrcs Wcs hWcs
  -- D with D.rho = rhoc and D.W = W': accepted datumhc-1486.
  obtain ⟨D, hDrho, hDW, -⟩ :=
    Input2CircleDatumHc478.datum_of_fields rhoc hrc hmp h0 hadd hper W' hWn hW0 hWadd hWper hWc
  refine ⟨Dcs, hDcs, Grcs, hGrcs, Wcs, hWcs, D, ?_, ?_⟩
  · intro s n
    rw [hDrho s n]
    exact hcoord s n
  · intro s z
    rw [hDW s]
    exact hWfield s z

/-- Reassembly at a given datum: the telescope of 538 src:73-137 (sliced) and the body of
538 src:138-156 with only the verified child bindings `core_dense`, `gamma_package` of 538. -/
theorem reassembly_at_datum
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
    (hW : ∀ (s : ℝ) (z : CValue), D.W s z = Wcs (Real.cos s) (Real.sin s) z) :
    ({ domain := C, toFun := C.subtype ∘ₗ B } : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) →ₗ.[ℂ] Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})).IsClosable ∧
    IsSelfAdjoint ({ domain := C, toFun := C.subtype ∘ₗ B } : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) →ₗ.[ℂ] Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})).closure := by
  -- hc, hp: accepted circlehchp-1577 (CIRCLE-HC-HP), on the same telescope.
  obtain ⟨hc, hp⟩ := Input2CircleBindersLiteral538.circle_hc_hp C hC B hBeval Dcs hDcs Grcs hGrcs
    Wcs hWcs D hrho hW
  -- hb: accepted circlehb-1576 at that hp.
  have hb := Input2CircleHbLiteral538.circle_hb C hC B hBeval Dcs hDcs Grcs hGrcs Wcs hWcs D hrho
    hW hp
  -- htype: accepted htypeall-1576.
  have htype := Input2HtypeLiteral521All.htype_all C hC B hBeval Dcs hDcs Grcs hGrcs Wcs hWcs D
    hrho hW
  -- hBs: accepted literalsymmetric-1512.
  have hBs := Input2RepresentedSymmetric516.represented_symmetric C hC B hBeval
  -- G, hGG, hGi, hGC, hGB: gammal2-998 and core-Gamma consumer 376 (gamctl-1221 family).
  obtain ⟨G, hGG, hGi, hGC, hGB⟩ :=
    Input2AngularSALiteral538.gamma_package C B Input2ActualGammaL2Isometry998.gammaL2Equiv998
      (fun x => Input2ActualGammaL2Isometry998.gammaL2Fun998_sq x)
      (Input2RepresentedCoreGamma376.represented_core_gamma376 C hC B hBeval)
  -- closure package: accepted closuresa-1577.
  exact Input2CoreClosureSA538.closure_isSelfAdjoint _ D C (Input2AngularSALiteral538.core_dense C hC) B hBs hc hp hb G hGG hGi
    hGC hGB htype

theorem actual_angular_selfAdjoint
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
                ((n : Euc3) 1) (f (n : Euc3))) - f (n : Euc3))) :
    ({ domain := C, toFun := C.subtype ∘ₗ B } : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) →ₗ.[ℂ] Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})).IsClosable ∧
    IsSelfAdjoint ({ domain := C, toFun := C.subtype ∘ₗ B } : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) →ₗ.[ℂ] Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})).closure := by
  -- Circle datum constructed inside (not hypotheses): the closed helper `constructed_datum`.
  obtain ⟨Dcs, hDcs, Grcs, hGrcs, Wcs, hWcs, D, hrho, hW⟩ := constructed_datum
  -- Reassembly of 538 src:138-156 at the constructed datum (owned helper `reassembly_at_datum`).
  exact reassembly_at_datum C hC B hBeval Dcs hDcs Grcs hGrcs Wcs hWcs D hrho hW

end Input2AngularSAActual539

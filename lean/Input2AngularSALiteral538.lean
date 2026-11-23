import Input2HtypeLiteral521All
import Input2CoreClosureSA538
import Input2CircleBindersLiteral538
import Input2CircleHbLiteral538
import Input2RepresentedCoreDensity341
import Input2RepresentedCoreGamma376
import Input2ActualGammaL2Isometry998

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269 MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace

namespace Input2AngularSALiteral538

/-- Density of the literal represented core (accepted repdense-1123, through `Metric.dense_iff`). -/
theorem core_dense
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
          hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x) :
    Dense (C : Set (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))) := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨y, hy⟩ := Input2RepresentedCoreDensity341.represented_core_dense C hC x r hr
  exact ⟨(y : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})), by rw [Metric.mem_ball, dist_eq_norm]; exact hy, y.property⟩

/-- Package for an isometric equivalence `E` of a complex inner product space `H` with
`E (E x) = -x` that preserves a submodule `C` and anticommutes with `B : C →ₗ[ℂ] C` (the two
conjuncts of the accepted core-Gamma consumer 376, as the hypothesis `h376`): `E` as a continuous
linear map supplies `G, hGG, hGi, hGC, hGB` of the accepted closure package. Stated for an abstract
`H`; instantiated below at the literal carrier and `E := gammaL2Equiv998` (accepted gammal2-998). -/
theorem gamma_package {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Submodule ℂ H) (B : C →ₗ[ℂ] C)
    (E : H ≃ₗᵢ[ℂ] H) (hEE : ∀ x : H, E (E x) = -x)
    (h376 : (∀ x : H, E x ∈ C ↔ x ∈ C) ∧
      (∀ u : C, ∃ hu : E (u : H) ∈ C, (B ⟨E (u : H), hu⟩ : H) = -(E (B u : H)))) :
    ∃ G : H →L[ℂ] H, (∀ x : H, G (G x) = -x) ∧
      (∀ a b : H, ⟪G a, G b⟫_ℂ = ⟪a, b⟫_ℂ) ∧
      ∃ hGC : ∀ u : C, G (u : H) ∈ C, ∀ u : C, (B ⟨G (u : H), hGC u⟩ : H) = -G (B u) := by
  obtain ⟨G, hGe⟩ : ∃ G : H →L[ℂ] H, ∀ x : H, G x = E x :=
    ⟨E.toLinearIsometry.toContinuousLinearMap, fun x => by
      rw [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]⟩
  have hGG : ∀ x : H, G (G x) = -x := by
    intro x
    rw [hGe, hGe]
    exact hEE x
  have hGi : ∀ a b : H, ⟪G a, G b⟫_ℂ = ⟪a, b⟫_ℂ := by
    intro a b
    rw [hGe a, hGe b]
    exact LinearIsometryEquiv.inner_map_map E a b
  have hGC : ∀ u : C, G (u : H) ∈ C := by
    intro u
    rw [hGe]
    exact (h376.1 u).2 u.property
  refine ⟨G, hGG, hGi, hGC, ?_⟩
  intro u
  obtain ⟨hu, h⟩ := h376.2 u
  have hmk : (⟨G (u : H), hGC u⟩ : C) = ⟨E (u : H), hu⟩ := Subtype.ext (hGe u)
  rw [hmk, hGe (B u : H)]
  exact h

theorem angular_closure_selfAdjoint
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
    gamma_package C B Input2ActualGammaL2Isometry998.gammaL2Equiv998
      (fun x => Input2ActualGammaL2Isometry998.gammaL2Fun998_sq x)
      (Input2RepresentedCoreGamma376.represented_core_gamma376 C hC B hBeval)
  -- closure package: accepted closuresa-1577.
  exact Input2CoreClosureSA538.closure_isSelfAdjoint _ D C (core_dense C hC) B hBs hc hp hb G hGG hGi
    hGC hGB htype

end Input2AngularSALiteral538

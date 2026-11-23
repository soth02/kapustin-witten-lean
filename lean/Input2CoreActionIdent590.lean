import Input2LiteralCoreGap565

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff BigOperators

namespace Input2CoreActionIdent590

theorem core_action_mem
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
    (act : (Euc3 → CValue) → Sphere3 → CValue)
    (hact : ∀ (g : Euc3 → CValue) (n : Sphere3), act g n =
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ g (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
          ((n : Euc3) 1) (g (n : Euc3))) - g (n : Euc3))
    (f : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (ho : MemLp (act f) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) :
    ∃ hx : hi.toLp (fun n : Sphere3 => f (n : Euc3)) ∈ C,
      (B ⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hx⟩ :
        Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) = ho.toLp (act f) := by
  -- hBeval at the literal integrand; `ho` is moved to it along `hact f` (pointwise, hence a.e.).
  obtain ⟨hx, h⟩ := hBeval f hf hi (ho.ae_eq (Filter.Eventually.of_forall (hact f)))
  exact ⟨hx, h.trans (MemLp.toLp_congr _ ho
    (Filter.Eventually.of_forall (fun n => (hact f n).symm)))⟩

theorem core_action_ident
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
    (act : (Euc3 → CValue) → Sphere3 → CValue)
    (hact : ∀ (g : Euc3 → CValue) (n : Sphere3), act g n =
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ g (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
          ((n : Euc3) 1) (g (n : Euc3))) - g (n : Euc3))
    (f : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (ho : MemLp (act f) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (u : C)
    (hu : (u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) = hi.toLp (fun n : Sphere3 => f (n : Euc3))) :
    (B u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) = ho.toLp (act f) := by
  obtain ⟨hx, h⟩ := core_action_mem C B hBeval act hact f hf hi ho
  have hux : u = ⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hx⟩ := Subtype.ext hu
  subst hux
  exact h

end Input2CoreActionIdent590

import Input2JoinDValue1607
import Input2JoinDOperator590
import Input2CoreActionIdent590
import JoinMembership

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory Filter Topology
open scoped ContDiff BigOperators

namespace Input2CoreFieldSeq591

theorem core_field_seq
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
    (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x =
      Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition
          (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1))
    (Cτ : ℝ)
    (henergy : ∀ j : ℕ,
      ∫⁻ (n : Sphere3),
          (∑ i : Fin 3, ENNReal.ofReal
            (|fderiv ℝ (χ j) (n : Euc3)
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1))| ^ 2))
          ∂((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) ≤
        ENNReal.ofReal (3 * Cτ ^ 2 / ((j : ℝ) + 1) ^ 2 *
          (2 * Real.pi * (2 * ((j : ℝ) + 1) + Real.log 2))))
    (hT : ∀ (omega : Sphere3) (j : Fin 3) (z : CValue),
      ‖Input2ActualAngularPrincipal268.tangentialC (fun i => (omega : Euc3) i) j z‖ ≤ 2 * ‖z‖)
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
    (M : ℝ) (hM : ∀ n : Sphere3, ‖f (n : Euc3)‖ ≤ M)
    (hsplit : ∀ (j : ℕ) (n : Sphere3),
      act (fun x => ((χ j x : ℝ) : ℂ) • f x) n =
        ((χ j (n : Euc3) : ℝ) : ℂ) • act f n +
          ∑ i : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun l => (n : Euc3) l) i
            (((fderiv ℝ (χ j) (n : Euc3)
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1)) : ℝ) : ℂ) •
              f (n : Euc3)))
    (hb : Tendsto (fun j : ℕ => 12 * M ^ 2 * (3 * Cτ ^ 2 / ((j : ℝ) + 1) ^ 2 *
      (2 * Real.pi * (2 * ((j : ℝ) + 1) + Real.log 2)))) atTop (𝓝 0))
    (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (ho : MemLp (act f) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hwj : ∀ j : ℕ, MemLp (fun n : Sphere3 => ((χ j (n : Euc3) : ℝ) : ℂ) • f (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hoj : ∀ j : ℕ, MemLp (act (fun x => ((χ j x : ℝ) : ℂ) • f x)) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (u : C)
    (hu : hi.toLp (fun n : Sphere3 => f (n : Euc3)) =
      (u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))) :
    ∃ (w : ℕ → Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) (hw : ∀ j, w j ∈ C0) (hwC : ∀ j, w j ∈ C),
      Tendsto (fun j => ‖w j - (u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖) atTop (𝓝 0) ∧
      Tendsto (fun j => ‖(B ⟨w j, hwC j⟩ : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) -
        (B u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖) atTop (𝓝 0) := by
  let g : ℕ → Euc3 → CValue := fun j x => ((χ j x : ℝ) : ℂ) • f x
  let w := fun j => (hwj j).toLp (fun n : Sphere3 => g j (n : Euc3))
  have hJ := fun j => Input2JoinMembership584.cutoff_core_membership χ hχ f hf.1 hf.2 j
  have hw : ∀ j, w j ∈ C0 := by
    intro j
    exact (hC0 (w j)).mpr ⟨g j, hJ j, hwj j, rfl⟩
  have hwC : ∀ j, w j ∈ C := by
    intro j
    exact (hC (w j)).mpr ⟨g j, ⟨(hJ j).1, fun n hn => ((hJ j).2 hn).1⟩, hwj j, rfl⟩
  refine ⟨w, hw, hwC, ?_, ?_⟩
  · rw [← hu]
    exact Input2JoinDValue588.cutoff_value_sigma χ hχ f hi hwj
  · have hBu := Input2CoreActionIdent590.core_action_ident C B hBeval act hact f hf hi ho u hu.symm
    have hBw := fun j => Input2CoreActionIdent590.core_action_ident C B hBeval act hact
      (g j) ⟨(hJ j).1, fun n hn => ((hJ j).2 hn).1⟩
      (hwj j) (hoj j) ⟨w j, hwC j⟩ rfl
    simp only [hBu, hBw]
    exact Input2JoinDOperator590.cutoff_operator_sigma χ hχ Cτ henergy hT act f M hM hsplit hb ho hoj


end Input2CoreFieldSeq591

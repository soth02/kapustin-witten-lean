import Input2HDenseAssembly594
import Input2ActionContinuity581

set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory Metric Filter Topology
open scoped ContDiff BigOperators
namespace Input2HDenseDischarge612

theorem hdense_literal_four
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
    (Cτ : ℝ) (hCτ : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ Cτ)
    (h1 : ∀ t : ℝ, 1 ≤ t → deriv Real.smoothTransition t = 0)
    (hflat : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)),
      (x 0 ^ 2 + x 1 ^ 2 < Real.exp (-(4 * ((j : ℝ) + 1))) ∨
        Real.exp (-(2 * ((j : ℝ) + 1))) < x 0 ^ 2 + x 1 ^ 2) →
      fderiv ℝ (χ j) x = 0)
    (h1d : ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ ≤ ε₂ → ε₂ ≤ 1 →
      ∫⁻ b in Set.Ioo (0 : ℝ) 1,
          Set.indicator {b : ℝ | ε₁ ≤ 1 - b ^ 2 ∧ 1 - b ^ 2 ≤ ε₂}
            (fun b => ENNReal.ofReal (1 / (1 - b ^ 2))) b ≤
        ENNReal.ofReal (Real.log (2 * ε₂ / ε₁)))
    (hT : ∀ (omega : Sphere3) (j : Fin 3) (z : CValue),
      ‖Input2ActualAngularPrincipal268.tangentialC (fun i => (omega : Euc3) i) j z‖ ≤ 2 * ‖z‖)
    (hcomm : ∀ (χ : Euc3 → ℝ) (f : Euc3 → CValue) (q : Euc3),
      DifferentiableAt ℝ χ q → DifferentiableAt ℝ f q →
      (∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
            (fderiv ℝ (fun x => ((χ x : ℝ) : ℂ) • f x) q
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
        Input2ActualRadialClifford268.radialGamma (fun j => q j)
          (Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
            ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1) (((χ q : ℝ) : ℂ) • f q)) -
        ((χ q : ℝ) : ℂ) • f q =
      ((χ q : ℝ) : ℂ) •
        ((∑ j : Fin 3,
            Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
              (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => q j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
              ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1) (f q)) - f q) +
        ∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
          (((fderiv ℝ χ q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) : ℝ) : ℂ) •
            f q)) :
    ∀ (u : C) (ε : ℝ), 0 < ε → ∃ (w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) (hw : w ∈ C0) (hwC : w ∈ C),
      ‖w - (u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖ < ε ∧
      ‖(B ⟨w, hwC⟩ : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) -
        (B u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖ < ε := by
  exact Input2HDenseAssembly594.hdense_literal C hC B hBeval C0 hC0 χ hχ Cτ hCτ h1 hflat h1d hT hcomm
    (fun g hg hs => Input2ActionContinuity581.action_continuous g hg hs)


end Input2HDenseDischarge612

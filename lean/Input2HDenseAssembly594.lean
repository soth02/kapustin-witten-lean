import Input2DenseOfSeq591
import Input2CoreFieldSeq591
import Input2TelMemLp592
import LiteralSplit
import Input2CutoffEnergy588
import EnergyLimit

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory Metric Filter Topology
open scoped ContDiff BigOperators

namespace Input2HDenseAssembly594

set_option maxHeartbeats 800000 in
theorem hseq_literal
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
            f q))
    (hcont : ∀ (g : Euc3 → CValue), ContDiff ℝ ∞ g →
      tsupport (fun n : Sphere3 => g (n : Euc3)) ⊆ {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)} →
      Continuous (fun n : Sphere3 =>
        (∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
            (fderiv ℝ g (n : Euc3)
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
        Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
          (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
            (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
            ((n : Euc3) 1) (g (n : Euc3))) - g (n : Euc3))) :
    ∀ u : C, ∃ (w : ℕ → Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) (hw : ∀ j, w j ∈ C0) (hwC : ∀ j, w j ∈ C),
      Tendsto (fun j => ‖w j - (u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖) atTop (𝓝 0) ∧
      Tendsto (fun j => ‖(B ⟨w j, hwC j⟩ : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) -
        (B u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖) atTop (𝓝 0) := by
  intro u

  obtain ⟨f, hf, hi, hu⟩ := (hC u).mp u.2
  obtain ⟨M, hM⟩ := Input2TelMemLp592.tel_bound f hf
  let act : (Euc3 → CValue) → Sphere3 → CValue := fun g n =>
    (∑ j : Fin 3,
      Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
        (fderiv ℝ g (n : Euc3)
          ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
    Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
      (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
        (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
        ((n : Euc3) 1) (g (n : Euc3))) - g (n : Euc3)
  have hact : ∀ g n, act g n = _ := fun _ _ => rfl
  exact Input2CoreFieldSeq591.core_field_seq C hC B hBeval C0 hC0 χ hχ Cτ
    (fun j => Input2CutoffEnergy588.cutoff_energy χ hχ Cτ hCτ h1 hflat h1d j)
    hT act hact f hf M hM
    (Input2LiteralSplit592.literal_hsplit hcomm χ hχ act hact f hf.1)
    (Input2EnergyLimit581.energy_bound_tendsto_zero (12 * M ^ 2) Cτ)
    hi (Input2TelMemLp592.tel_memLp_act act hact hcont f hf)
    (Input2TelMemLp592.tel_memLp_cut χ hχ f hf)
    (Input2TelMemLp592.tel_memLp_act_cut χ hχ act hact hcont f hf) u hu

theorem hdense_literal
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
            f q))
    (hcont : ∀ (g : Euc3 → CValue), ContDiff ℝ ∞ g →
      tsupport (fun n : Sphere3 => g (n : Euc3)) ⊆ {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)} →
      Continuous (fun n : Sphere3 =>
        (∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
            (fderiv ℝ g (n : Euc3)
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
        Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
          (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
            (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
            ((n : Euc3) 1) (g (n : Euc3))) - g (n : Euc3))) :
    ∀ (u : C) (ε : ℝ), 0 < ε → ∃ (w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) (hw : w ∈ C0) (hwC : w ∈ C),
      ‖w - (u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖ < ε ∧
      ‖(B ⟨w, hwC⟩ : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) -
        (B u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖ < ε := by
  exact Input2DenseOfSeq591.dense_of_seq C B C0
    (hseq_literal C hC B hBeval C0 hC0 χ hχ Cτ hCτ h1 hflat h1d hT hcomm hcont)

end Input2HDenseAssembly594

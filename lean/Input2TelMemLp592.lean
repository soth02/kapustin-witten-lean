import Input2LiteralCoreGap565
import JoinMembership
import Input2SphereMemLp581

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff BigOperators

namespace Input2TelMemLp592

theorem tel_bound (f : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) :
    ∃ M : ℝ, ∀ n : Sphere3, ‖f (n : Euc3)‖ ≤ M := by
  obtain ⟨M, -, hM⟩ := Input2SphereMemLp581.continuous_bound_sphere
    (fun n : Sphere3 => f (n : Euc3)) (hf.1.continuous.comp continuous_subtype_val)
  exact ⟨M, hM⟩

theorem tel_memLp_cut (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x =
      Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition
          (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1))
    (f : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) :
    ∀ j : ℕ, MemLp (fun n : Sphere3 => ((χ j (n : Euc3) : ℝ) : ℂ) • f (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) := by
  intro j
  have hJ := Input2JoinMembership584.cutoff_core_membership χ hχ f hf.1 hf.2 j
  exact Input2SphereMemLp581.continuous_memLp_sphere _
    (hJ.1.continuous.comp continuous_subtype_val) _ 2

theorem tel_memLp_act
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
            ((n : Euc3) 1) (g (n : Euc3))) - g (n : Euc3)))
    (f : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) :
    MemLp (act f) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) := by
  have h := hcont f hf.1 hf.2
  rw [show act f = _ from funext (hact f)]
  exact Input2SphereMemLp581.continuous_memLp_sphere _ h _ 2

theorem tel_memLp_act_cut (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x =
      Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition
          (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1))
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
            ((n : Euc3) 1) (g (n : Euc3))) - g (n : Euc3)))
    (f : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) :
    ∀ j : ℕ, MemLp (act (fun x => ((χ j x : ℝ) : ℂ) • f x)) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) := by
  intro j
  have hJ := Input2JoinMembership584.cutoff_core_membership χ hχ f hf.1 hf.2 j
  exact tel_memLp_act act hact hcont (fun x => ((χ j x : ℝ) : ℂ) • f x)
    ⟨hJ.1, Set.Subset.trans hJ.2 (fun n hn => hn.1)⟩

end Input2TelMemLp592

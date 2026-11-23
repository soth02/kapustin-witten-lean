import LogSmooth
import Input2AngularFullActionLinearity336

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946
open scoped ContDiff BigOperators

namespace Input2LiteralSplit592

set_option maxHeartbeats 800000 in
theorem literal_hsplit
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
    (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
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
    (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) :
    ∀ (j : ℕ) (n : Sphere3),
      act (fun x => ((χ j x : ℝ) : ℂ) • f x) n =
        ((χ j (n : Euc3) : ℝ) : ℂ) • act f n +
          ∑ i : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun l => (n : Euc3) l) i
            (((fderiv ℝ (χ j) (n : Euc3)
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1)) : ℝ) : ℂ) •
              f (n : Euc3))  := by
  intro j n
  have hc : DifferentiableAt ℝ (χ j) (n : Euc3) :=
    ((Input2LogCutoff573.log_cutoff_smooth χ hχ j).differentiable (by simp)).differentiableAt
  have hd : DifferentiableAt ℝ f (n : Euc3) :=
    (hf.differentiable (by simp)).differentiableAt
  rw [hact, hact]
  exact hcomm (χ j) f (n : Euc3) hc hd

end Input2LiteralSplit592

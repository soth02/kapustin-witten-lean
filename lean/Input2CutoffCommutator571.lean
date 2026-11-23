import Input2AngularFullActionLinearity336
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped BigOperators

namespace Input2CutoffCommutator571

/-- Leibniz rule for the complexified real cutoff, evaluated on one direction `v`. -/
theorem fderiv_ofReal_smul_apply (χ : Euc3 → ℝ) (f : Euc3 → CValue) (q : Euc3)
    (hχ : DifferentiableAt ℝ χ q) (hf : DifferentiableAt ℝ f q) (v : Euc3) :
    fderiv ℝ (fun x => ((χ x : ℝ) : ℂ) • f x) q v =
      ((χ q : ℝ) : ℂ) • fderiv ℝ f q v + ((fderiv ℝ χ q v : ℝ) : ℂ) • f q := by
  have hc : HasFDerivAt (fun x => ((χ x : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ χ q)) q :=
    Complex.ofRealCLM.hasFDerivAt.comp q hχ.hasFDerivAt
  rw [(hc.smul hf.hasFDerivAt).fderiv]
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply]

/-- The tangential sum of the literal action splits for `χ • f`. -/
theorem tangential_sum_ofReal_smul (χ : Euc3 → ℝ) (f : Euc3 → CValue) (q : Euc3)
    (hχ : DifferentiableAt ℝ χ q) (hf : DifferentiableAt ℝ f q) :
    (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
          (fderiv ℝ (fun x => ((χ x : ℝ) : ℂ) • f x) q
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) =
      ((χ q : ℝ) : ℂ) •
        (∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
            (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) +
      ∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
        (((fderiv ℝ χ q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) : ℝ) : ℂ) •
          f q) := by
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_ofReal_smul_apply χ f q hχ hf,
    Input2ActualAngularPrincipal268.tangentialC_add,
    Input2ActualAngularPrincipal268.tangentialC_smul]

theorem cutoff_commutator (χ : Euc3 → ℝ) (f : Euc3 → CValue) (q : Euc3)
    (hχ : DifferentiableAt ℝ χ q) (hf : DifferentiableAt ℝ f q) :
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
          f q) := by
  rw [tangential_sum_ofReal_smul χ f q hχ hf,
    Input2AngularFullActionLinearity336.complexPot_smul,
    Input2ActualAngularPrincipal268.radialGamma_smul, smul_sub, smul_sub]
  abel

end Input2CutoffCommutator571

import Input2CommPointwise581
import Input2HchartMap491
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

set_option autoImplicit false

open MeasureTheory Metric KWSzaHtail258 Input2PolarTensorCore946
open scoped BigOperators

namespace Input2CommEnergy588

/-- Pointwise step (informative control (ii)): the accepted `comm_pointwise` bound at one point
of the sphere, with the field bounded by `M`, pushed into `ℝ≥0∞`. -/
theorem comm_energy_pointwise
    (hT : ∀ (omega : Sphere3) (j : Fin 3) (z : CValue),
      ‖Input2ActualAngularPrincipal268.tangentialC (fun i => (omega : Euc3) i) j z‖ ≤ 2 * ‖z‖)
    (M : ℝ) (n : Sphere3) (a : Fin 3 → ℝ) (z : CValue) (hz : ‖z‖ ≤ M) :
    ENNReal.ofReal (‖∑ i : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun l => (n : Euc3) l) i
            (((a i : ℝ) : ℂ) • z)‖ ^ 2) ≤
      ENNReal.ofReal (12 * M ^ 2) * ∑ i : Fin 3, ENNReal.ofReal (|a i| ^ 2) := by
  have h1 := Input2CommPointwise581.comm_pointwise hT n a z
  have hz2 : ‖z‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hs0 : 0 ≤ ∑ i : Fin 3, a i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  have h2 : ‖∑ i : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun l => (n : Euc3) l) i
            (((a i : ℝ) : ℂ) • z)‖ ^ 2 ≤ 12 * M ^ 2 * ∑ i : Fin 3, |a i| ^ 2 := by
    have habs : ∑ i : Fin 3, |a i| ^ 2 = ∑ i : Fin 3, a i ^ 2 := by
      simp only [sq_abs]
    rw [habs]
    calc _ ≤ 12 * (∑ i : Fin 3, a i ^ 2) * ‖z‖ ^ 2 := h1
      _ ≤ 12 * (∑ i : Fin 3, a i ^ 2) * M ^ 2 :=
          mul_le_mul_of_nonneg_left hz2 (mul_nonneg (by norm_num) hs0)
      _ = 12 * M ^ 2 * ∑ i : Fin 3, a i ^ 2 := by ring
  calc _ ≤ ENNReal.ofReal (12 * M ^ 2 * ∑ i : Fin 3, |a i| ^ 2) := ENNReal.ofReal_le_ofReal h2
    _ = ENNReal.ofReal (12 * M ^ 2) * ENNReal.ofReal (∑ i : Fin 3, |a i| ^ 2) :=
        ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (12 * M ^ 2) * ∑ i : Fin 3, ENNReal.ofReal (|a i| ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg |a i|)]

theorem comm_energy (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ) (C : ℝ)
    (henergy : ∀ j : ℕ,
      ∫⁻ (n : Sphere3),
          (∑ i : Fin 3, ENNReal.ofReal
            (|fderiv ℝ (χ j) (n : Euc3)
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1))| ^ 2))
          ∂((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) ≤
        ENNReal.ofReal (3 * C ^ 2 / ((j : ℝ) + 1) ^ 2 *
          (2 * Real.pi * (2 * ((j : ℝ) + 1) + Real.log 2))))
    (hT : ∀ (omega : Sphere3) (j : Fin 3) (z : CValue),
      ‖Input2ActualAngularPrincipal268.tangentialC (fun i => (omega : Euc3) i) j z‖ ≤ 2 * ‖z‖)
    (f : Euc3 → CValue) (M : ℝ) (hM : ∀ n : Sphere3, ‖f (n : Euc3)‖ ≤ M) (j : ℕ) :
    ∫⁻ (n : Sphere3),
        ENNReal.ofReal (‖∑ i : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun l => (n : Euc3) l) i
            (((fderiv ℝ (χ j) (n : Euc3)
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1)) : ℝ) : ℂ) •
              f (n : Euc3))‖ ^ 2)
        ∂((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) ≤
      ENNReal.ofReal (12 * M ^ 2 * (3 * C ^ 2 / ((j : ℝ) + 1) ^ 2 *
        (2 * Real.pi * (2 * ((j : ℝ) + 1) + Real.log 2)))) := by
  have hpt := fun n : Sphere3 => comm_energy_pointwise hT M n
    (fun i => fderiv ℝ (χ j) (n : Euc3)
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1))) (f (n : Euc3)) (hM n)
  have hM12 : (0 : ℝ) ≤ 12 * M ^ 2 := by positivity
  refine le_trans (lintegral_mono hpt) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hM12]
  exact mul_le_mul_left' (henergy j) _

end Input2CommEnergy588

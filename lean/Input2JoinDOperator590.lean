import Input2JoinOperator1604
import Input2CommEnergy588
import Input2L2Bridge581
import LogSmooth
import Input2LogCutoffProps573
import Input2PoleNull572

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Metric Filter Topology KWSzaHtail258 Input2PolarTensorCore946
open scoped BigOperators

namespace Input2JoinDOperator590

theorem cutoff_operator_sigma (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x =
      Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition
          (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1))
    (C : ℝ)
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
    (act : (Euc3 → CValue) → Sphere3 → CValue)
    (f : Euc3 → CValue) (M : ℝ) (hM : ∀ n : Sphere3, ‖f (n : Euc3)‖ ≤ M)
    (hsplit : ∀ (j : ℕ) (n : Sphere3),
      act (fun x => ((χ j x : ℝ) : ℂ) • f x) n =
        ((χ j (n : Euc3) : ℝ) : ℂ) • act f n +
          ∑ i : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun l => (n : Euc3) l) i
            (((fderiv ℝ (χ j) (n : Euc3)
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1)) : ℝ) : ℂ) •
              f (n : Euc3)))
    (hb : Tendsto (fun j : ℕ => 12 * M ^ 2 * (3 * C ^ 2 / ((j : ℝ) + 1) ^ 2 *
      (2 * Real.pi * (2 * ((j : ℝ) + 1) + Real.log 2)))) atTop (𝓝 0))
    (hg : MemLp (act f) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hA : ∀ j : ℕ, MemLp (act (fun x => ((χ j x : ℝ) : ℂ) • f x)) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) :
    Tendsto (fun j : ℕ =>
      ‖(hA j).toLp (act (fun x => ((χ j x : ℝ) : ℂ) • f x)) - hg.toLp (act f)‖)
      atTop (𝓝 0) := by
  have hp := Input2LogCutoffProps573.log_cutoff_props χ hχ
  have hm : ∀ j, Measurable (fun n : Sphere3 => χ j (n : Euc3)) := by
    intro j
    exact ((Input2LogCutoff573.log_cutoff_smooth χ hχ j).continuous.comp
      continuous_subtype_val).measurable
  have hl : ∀ᵐ n : Sphere3 ∂((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      Tendsto (fun j => χ j (n : Euc3)) atTop (𝓝 1) :=
    Input2PoleNull572.ae_off_pole.mono (fun n hn => hp.2.2.2 n hn)
  have hc := fun j => Input2CommEnergy588.comm_energy χ C henergy hT f M hM j
  exact Input2JoinOperator584.cutoff_operator_limit
    ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (fun u v hu hv => Input2L2Bridge581.norm_sq_toLp_sub_eq_integral hu hv)
    (act f) hg (fun j n => χ j (n : Euc3)) hm
    (fun j n => hp.1 j n) (fun j n => hp.2.1 j n) hl
    (fun j => act (fun x => ((χ j x : ℝ) : ℂ) • f x))
    (fun j n => ∑ i : Fin 3,
      Input2ActualAngularPrincipal268.tangentialC (fun l => (n : Euc3) l) i
        (((fderiv ℝ (χ j) (n : Euc3)
          ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1)) : ℝ) : ℂ) •
          f (n : Euc3))) hA hsplit
    (fun j : ℕ => 12 * M ^ 2 * (3 * C ^ 2 / ((j : ℝ) + 1) ^ 2 *
      (2 * Real.pi * (2 * ((j : ℝ) + 1) + Real.log 2)))) hc hb

end Input2JoinDOperator590

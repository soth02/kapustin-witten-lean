import Input2JoinValue1604
import Input2L2Bridge581
import LogSmooth
import Input2LogCutoffProps573
import Input2PoleNull572

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Metric Filter Topology

namespace Input2JoinDValue588

theorem cutoff_ae_one
    (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x =
      Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition
          (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1))
    : ∀ᵐ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}),
        Tendsto (fun j => χ j n) atTop (𝓝 1) := by
  exact Input2PoleNull572.ae_off_pole.mono (fun n hn =>
    (Input2LogCutoffProps573.log_cutoff_props χ hχ).2.2.2 n hn)

theorem cutoff_value_sigma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x =
      Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition
          (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1))
    (f : EuclideanSpace ℝ (Fin 3) → E)
    (hg : MemLp (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => f (n : EuclideanSpace ℝ (Fin 3))) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (hw : ∀ j : ℕ, MemLp (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        ((χ j (n : EuclideanSpace ℝ (Fin 3)) : ℝ) : ℂ) • f (n : EuclideanSpace ℝ (Fin 3))) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})) :
    Tendsto (fun j : ℕ =>
      ‖(hw j).toLp (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          ((χ j (n : EuclideanSpace ℝ (Fin 3)) : ℝ) : ℂ) • f (n : EuclideanSpace ℝ (Fin 3))) -
        hg.toLp (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => f (n : EuclideanSpace ℝ (Fin 3)))‖)
      atTop (𝓝 0) := by
  have hp := Input2LogCutoffProps573.log_cutoff_props χ hχ
  exact Input2JoinValue584.cutoff_value_limit
    (X := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) _
    (fun u v hu hv => Input2L2Bridge581.norm_sq_toLp_sub_eq_integral hu hv)
    (fun n => f n) hg (fun j n => χ j n)
    (fun j => ((Input2LogCutoff573.log_cutoff_smooth χ hχ j).continuous.comp
      continuous_subtype_val).measurable)
    (fun j n => hp.1 j n) (fun j n => hp.2.1 j n)
    (cutoff_ae_one χ hχ) hw

end Input2JoinDValue588

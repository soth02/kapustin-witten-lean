import Trace
set_option autoImplicit false
open scoped BigOperators RealInnerProductSpace
namespace Input1AnnularTrace011
theorem trace_lift (chi : ℝ → ℝ) (g : E → ℝ) (x : E) (j : Fin 3)
    (hx : x ≠ 0) (hchi : DifferentiableAt ℝ chi ‖x‖)
    (hg : DifferentiableAt ℝ g (radial x)) :
    trace (fderiv ℝ (fun y : E => (chi ‖y‖ * g (radial y)) • tangent (radial y) j) x) =
      (chi ‖x‖ / ‖x‖) *
        ((fderiv ℝ g (radial x)) (tangent (radial x) j) - 2 * (radial x) j * g (radial x)) := by
  have hr : HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ (radial x)) x := by
    convert norm_derivative x hx using 1
    ext v
    simp [radial, inner_smul_left]
  have hN : HasFDerivAt radial (normalMap ‖x‖⁻¹ (radial x)) x := radial_derivative x hx
  have hc := hchi.hasDerivAt.comp_hasFDerivAt x hr
  have hG := hg.hasFDerivAt.comp x hN
  have ht := (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hN).smul hN).const_sub (axis j)
  have hf := (hc.mul hG).smul ht
  simp only [Function.comp_def] at hf
  change trace (fderiv ℝ (fun y : E => (chi ‖y‖ * g (radial y)) •
    (axis j - (radial y) j • radial y)) x) = _
  calc
    _ = trace _ := congrArg trace hf.fderiv
    _ = _ := by
      simpa only [div_eq_mul_inv, tangent] using
        trace_product ‖x‖⁻¹ (chi ‖x‖) (deriv chi ‖x‖) (g (radial x))
          (radial x) (radial_unit x hx) (fderiv ℝ g (radial x)) j
theorem annular_tangent_divergence
    (chi : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3)
    (hx : x ≠ 0)
    (hchi : DifferentiableAt ℝ chi ‖x‖)
    (hg : DifferentiableAt ℝ g (‖x‖⁻¹ • x)) :
    (∑ i : Fin 3,
      (EuclideanSpace.proj (𝕜 := ℝ) i)
        ((fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin 3) =>
            (chi ‖y‖ * g (‖y‖⁻¹ • y)) •
              (EuclideanSpace.single j (1 : ℝ) -
                ((EuclideanSpace.proj (𝕜 := ℝ) j) (‖y‖⁻¹ • y)) •
                  (‖y‖⁻¹ • y)))
          x) (EuclideanSpace.single i (1 : ℝ)))) =
      (chi ‖x‖ / ‖x‖) *
        ((fderiv ℝ g (‖x‖⁻¹ • x))
          (EuclideanSpace.single j (1 : ℝ) -
            ((EuclideanSpace.proj (𝕜 := ℝ) j) (‖x‖⁻¹ • x)) •
              (‖x‖⁻¹ • x)) -
          2 * ((EuclideanSpace.proj (𝕜 := ℝ) j) (‖x‖⁻¹ • x)) *
            g (‖x‖⁻¹ • x)) := by
  simpa only [trace, radial, tangent, axis, div_eq_mul_inv] using trace_lift chi g x j hx hchi hg
end Input1AnnularTrace011


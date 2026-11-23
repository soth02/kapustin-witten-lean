import RLap453
import Scale459

set_option autoImplicit false
noncomputable section
open KWCoordinateLaplacian KWRLap453 KWP7Ball459
namespace KWBoxGradientTransport

/-- The Euclidean axes map to the three Cartesian axes of the physical product. -/
noncomputable def chart : Space ≃L[ℝ] Point :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun p => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![p.1, p.2.1, p.2.2]
      left_inv := by
        intro x
        ext i
        fin_cases i <;> rfl
      right_inv := by intro p; rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }

private noncomputable def covector :
    (Point →L[ℝ] ℝ) ≃L[ℝ] (Space →L[ℝ] ℝ) :=
  chart.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)

/-- Both Hessian directions are transported by the same physical coordinate map. -/
theorem hessian_chart (f : Point → ℝ) (x v w : Space) :
    fderiv ℝ (fderiv ℝ (f ∘ chart)) x v w =
      fderiv ℝ (fderiv ℝ f) (chart x) (chart v) (chart w) := by
  have h : fderiv ℝ (f ∘ chart) = covector ∘ ((fderiv ℝ f) ∘ chart) := by
    funext z
    exact chart.comp_right_fderiv
  rw [h, covector.comp_fderiv, chart.comp_right_fderiv]
  rfl

theorem lap_chart (f : Point → ℝ) (x : Space) :
    lap (f ∘ chart) x = classicalLap f (chart x) := by
  simp only [lap, Fin.sum_univ_three, hessian_chart, classicalLap]
  congr 2

theorem chart_norm_le (x : Space) : ‖chart x‖ ≤ ‖x‖ := by
  change max ‖x 0‖ (max ‖x 1‖ ‖x 2‖) ≤ ‖x‖
  exact max_le (PiLp.norm_apply_le x 0) (max_le (PiLp.norm_apply_le x 1) (PiLp.norm_apply_le x 2))

theorem chart_mem_closedBall (P : Point) {x : Space} {r : ℝ}
    (hx : x ∈ Metric.closedBall (chart.symm P) r) : chart x ∈ Metric.closedBall P r := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hx ⊢
  have h := chart_norm_le (x-chart.symm P)
  rw [map_sub, chart.apply_symm_apply] at h
  exact h.trans hx

theorem physical_derivative_bound (f : Point → ℝ) (P : Point) :
    ‖fderiv ℝ f P‖ ≤ ‖fderiv ℝ (f ∘ chart) (chart.symm P)‖ *
      ‖(chart.symm : Point →L[ℝ] Space)‖ := by
  have e : (f ∘ chart) ∘ chart.symm = f := by ext x; simp
  have h := chart.symm.comp_right_fderiv (f := f ∘ chart) (x := P)
  rw [e] at h
  rw [h]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end KWBoxGradientTransport

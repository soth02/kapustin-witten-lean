import H1635

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace KWNewtonCutoff635
open KWP7Ball459 KWNewtonCutoff618

/-- S4c (2): local form of the truncated kernel inside radius 3 (outer transition off). -/
theorem phi_eventually_inner {ε : ℝ} {y : Space} (h3 : ‖y‖ < 3) :
    phi ε =ᶠ[𝓝 y] fun z => Real.smoothTransition (‖z‖ / ε - 1) * (4 * Real.pi * ‖z‖)⁻¹ := by
  have hopen : IsOpen {z : Space | ‖z‖ < 3} := isOpen_lt continuous_norm continuous_const
  filter_upwards [hopen.mem_nhds h3] with z hz
  have hz' : ‖z‖ - 3 ≤ 0 := by linarith [show ‖z‖ < 3 from hz]
  rw [phi, eta, Real.smoothTransition.zero_of_nonpos hz', sub_zero, div_eq_mul_inv]

set_option synthInstance.maxHeartbeats 200000 in
/-- S4c (3): the transition-region derivative bound (first attempt of `TransitionBoundProp`). -/
theorem transitionBound : TransitionBoundProp := by
  obtain ⟨C0, hC0⟩ := smoothTransition_deriv_bound
  have hC0' : 0 ≤ C0 := (norm_nonneg _).trans (hC0 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨(2 * C0 + 1) / (4 * Real.pi), by positivity, fun ε hε hε1 y hy => ?_⟩
  by_cases hin : ‖y‖ < ε
  · rw [fderiv_phi_inner hε (by linarith) hin, norm_zero]
    positivity
  · push_neg at hin
    have hpos : 0 < ‖y‖ := lt_of_lt_of_le hε hin
    have hy0 : y ≠ 0 := norm_pos_iff.1 hpos
    have h3 : ‖y‖ < 3 := by linarith
    have hn : HasFDerivAt (fun z : Space => ‖z‖) (fderiv ℝ (fun z : Space => ‖z‖) y) y :=
      ((contDiffAt_norm ℝ hy0 (n := 1)).differentiableAt le_rfl).hasFDerivAt
    have hs : HasFDerivAt (fun z : Space => ‖z‖ / ε - 1)
        (ε⁻¹ • fderiv ℝ (fun z : Space => ‖z‖) y) y := by
      have := (hn.const_mul ε⁻¹).sub_const 1
      simpa [div_eq_inv_mul] using this
    have hst : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (‖y‖ / ε - 1)) (‖y‖ / ε - 1) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable le_rfl _).hasDerivAt
    have H := (hst.comp_hasFDerivAt y hs).mul (kernel_hasFDerivAt hy0)
    simp only [Function.comp_def] at H
    rw [(phi_eventually_inner h3).fderiv_eq, H.fderiv]
    set a := ‖y‖ with ha
    set s := ‖y‖ / ε - 1 with hs_def
    have hsI : s ∈ Icc (0:ℝ) 1 := by
      constructor
      · rw [hs_def, sub_nonneg, le_div_iff₀ hε]; linarith
      · rw [hs_def, sub_le_iff_le_add, div_le_iff₀ hε]; linarith
    have hstb : ‖Real.smoothTransition s‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg s)]
      exact Real.smoothTransition.le_one s
    have hdn : ‖fderiv ℝ (fun z : Space => ‖z‖) y‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := y) lipschitzWith_one_norm
    have hK : ‖K' y‖ ≤ (4 * Real.pi * a ^ 3)⁻¹ * a := by
      rw [K', norm_neg]
      refine (norm_smul_le ((4 * Real.pi * ‖y‖ ^ 3)⁻¹) (innerSL ℝ y)).trans ?_
      rw [innerSL_apply_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have he : ε⁻¹ ≤ 2 * a⁻¹ := by
      rw [show 2 * a⁻¹ = (a / 2)⁻¹ by rw [inv_div, div_eq_mul_inv]]
      exact inv_anti₀ (by positivity) (by linarith)
    have h1 : ‖Real.smoothTransition s • K' y‖ ≤ 1 * ((4 * Real.pi * a ^ 3)⁻¹ * a) :=
      (norm_smul_le (Real.smoothTransition s) (K' y)).trans (mul_le_mul hstb hK (norm_nonneg _) zero_le_one)
    have h2 : ‖(4 * Real.pi * a)⁻¹ • deriv Real.smoothTransition s • ε⁻¹ •
        fderiv ℝ (fun z : Space => ‖z‖) y‖ ≤ (4 * Real.pi * a)⁻¹ * (C0 * (2 * a⁻¹ * 1)) := by
      refine (norm_smul_le (4 * Real.pi * a)⁻¹ (deriv Real.smoothTransition s • ε⁻¹ •
        fderiv ℝ (fun z : Space => ‖z‖) y)).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      refine (norm_smul_le (deriv Real.smoothTransition s) (ε⁻¹ •
        fderiv ℝ (fun z : Space => ‖z‖) y)).trans ?_
      refine mul_le_mul (hC0 s hsI) ?_ (norm_nonneg _) hC0'
      refine (norm_smul_le ε⁻¹ (fderiv ℝ (fun z : Space => ‖z‖) y)).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul he hdn (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    field_simp
    ring

end KWNewtonCutoff635

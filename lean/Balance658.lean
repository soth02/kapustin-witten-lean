import Terms658
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace Cutoff658
lemma sum_axis_apply (L : E →L[ℝ] ℝ) (v : E) :
    (∑ i : Fin 3, L (Inner650.axis i) * v i) = L v := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v)
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, Inner650.axis, smul_eq_mul, mul_comm] using h
lemma coordinate_fderiv {A : E → E} {y : E} (ha : DifferentiableAt ℝ A y) (i : Fin 3) (v : E) :
    fderiv ℝ (fun z => A z i) y v = (fderiv ℝ A y v) i := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y ha.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) h
lemma product_trace {p t : E → ℝ} {A : E → E} {y : E}
    (hp : DifferentiableAt ℝ p y) (ht : DifferentiableAt ℝ t y) (ha : DifferentiableAt ℝ A y) :
    (∑ i : Fin 3, (fderiv ℝ (fun z => (p z * t z) • A z) y (Inner650.axis i)) i) =
      p y * t y * (∑ i : Fin 3, fderiv ℝ (fun z => A z i) y (Inner650.axis i)) +
        p y * fderiv ℝ t y (A y) + t y * fderiv ℝ p y (A y) := by
  rw [fderiv_smul (hp.mul ht) ha, fderiv_mul hp ht]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [coordinate_fderiv ha]
  have he : ∀ i : Fin 3,
      (p y * t y * (fderiv ℝ A y (Inner650.axis i)) i +
        (p y * fderiv ℝ t y (Inner650.axis i) + t y * fderiv ℝ p y (Inner650.axis i)) * A y i) =
      p y * t y * (fderiv ℝ A y (Inner650.axis i)) i +
        p y * (fderiv ℝ t y (Inner650.axis i) * A y i) +
        t y * (fderiv ℝ p y (Inner650.axis i) * A y i) := by intro i; ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_axis_apply, sum_axis_apply]
theorem pointwise_balance (f : E → ℝ) (U : Set E) (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : E) {eps delta : ℝ} (he : 0 < eps) (hd : 0 < delta)
    (hUd : closedBall (0:E) (1+delta) ⊆ U) (y : E) :
    (∑ i : Fin 3, (fderiv ℝ (field f x eps delta) y (EuclideanSpace.single i 1)) i) =
      term0 f x eps delta y + term1 f x eps delta y + term2 f x eps delta y := by
  by_cases hy : y = x
  · subst y
    have hz := terms_zero_inner f he (show x ∈ ball x eps by simpa using he) (delta := delta)
    have hl : field f x eps delta =ᶠ[𝓝 x] (fun _ => (0:E)) := by
      filter_upwards [theta_locally_zero he (show x ∈ ball x eps by simpa using he)] with z hz
      simp [field, hz]
    rw [hl.fderiv_eq]
    simp [hz.1, hz.2.1, hz.2.2]
  · by_cases hu : y ∈ U
    · exact product_trace ((psi_c1 hd).differentiable le_rfl y)
        ((theta_c1 x he).differentiable le_rfl y)
        ((green_c1_at (hf.contDiffAt (hU.mem_nhds hu)) hy).differentiableAt le_rfl)
    · have hn : 1+delta < ‖y‖ := lt_of_not_ge (fun hn => hu (hUd (by simpa using hn)))
      have hz := terms_zero_outer f x y eps hd hn
      have hl : field f x eps delta =ᶠ[𝓝 y] (fun _ => (0:E)) := by
        filter_upwards [psi_locally_zero hd hn] with z hz
        simp [field, hz]
      rw [hl.fderiv_eq]
      simp [hz.1, hz.2.1, hz.2.2]
theorem cutoff_green_balance_general (f : E → ℝ) (U : Set E) (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : E) {eps delta : ℝ} (he : 0 < eps) (hd : 0 < delta)
    (hUd : closedBall (0:E) (1+delta) ⊆ U) : Balance f x eps delta := by
  have hz := DivCompact656.integral_divergence_compact_c1 (field f x eps delta)
    (field_c1 f U hU hf x he hd hUd) (field_support f x eps hd)
  have hi := part_b f U hU hf x he hd hUd
  have hp := funext (pointwise_balance f U hU hf x he hd hUd)
  rw [hp] at hz
  rw [integral_add (f := fun y => term0 f x eps delta y + term1 f x eps delta y)
    (g := term2 f x eps delta) (hi.1.add hi.2.1) hi.2.2, integral_add hi.1 hi.2.1] at hz
  exact hz.symm
theorem cutoff_green_balance (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hBU : closedBall (0:E) 1 ⊆ U) (hf : ContDiffOn ℝ 2 f U)
    (x : E) (hx : x ∈ ball (0:E) 1) (eps : ℝ) (heps : 0 < eps ∧ eps < (1-‖x‖)/4)
    (delta : ℝ) (hdelta : 0 < delta) (hUdelta : closedBall (0:E) (1+delta) ⊆ U) :
    Balance f x eps delta := cutoff_green_balance_general f U hU hf x heps.1 hdelta hUdelta
end Cutoff658

import DivCompact656
import InnerShell650
set_option autoImplicit false
set_option pp.fullNames true
#print DivCompact656.integral_divergence_compact_c1
#print Inner650.theta
#print Inner650.literalGreenField
#print Inner650.gamma_jet_off_zero
#print Shell640.psi
#print Shell640.chi
#print Shell640.cutoff_c1_and_mass
#print Shell640.psi_hasFDerivAt
#print Inner650.theta_hasFDerivAt
#print Inner650.grad
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace Cutoff658
abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def divA (f : E → ℝ) (x y : E) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun z => Inner650.literalGreenField f x z i) y (Inner650.axis i)
noncomputable def Balance (f : E → ℝ) (x : E) (eps delta : ℝ) : Prop :=
  0 = (∫ y, Shell640.psi delta y * Inner650.theta x eps y * divA f x y) +
    (∫ y, Shell640.psi delta y * fderiv ℝ (Inner650.theta x eps) y (Inner650.literalGreenField f x y)) +
    (∫ y, Inner650.theta x eps y * fderiv ℝ (Shell640.psi delta) y (Inner650.literalGreenField f x y))
lemma theta_zero {x y : E} {eps : ℝ} (heps : 0 < eps) (hy : y ∈ ball x eps) :
    Inner650.theta x eps y = 0 := by
  have h : (‖y-x‖-eps)/eps ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by have := mem_ball.1 hy; rw [dist_eq_norm] at this; linarith) heps.le
  simp [Inner650.theta, Shell640.chi, h]
lemma theta_locally_zero {x y : E} {eps : ℝ} (heps : 0 < eps) (hy : y ∈ ball x eps) :
    Inner650.theta x eps =ᶠ[𝓝 y] (fun _ => 0) := by
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  exact theta_zero heps hz
end Cutoff658

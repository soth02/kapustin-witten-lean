import KerRealCylinderObjects796
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! K4 child C1a (pointwise part of the polar norm identity), on the literal 796
objects. `cylinder X z p = exp(z/2) • U(p) (toSource (realize X (exp z • p)))`.
No analytic premise; no statement of the K4 endpoint is asserted here. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace KerRealOriginalCylinderExecution1161
open KWSequential713 KWCylinderObjects796 KWE3JetCarrier121
open KWKerRealSourceBindCore717 KWKerRealRadialBind718

/-- Norm factor 1/2 of J8 P: `toSource` is `-(1/2)` times a coordinate bijection. -/
theorem toSource_norm_sq (x : FieldValue) :
    ‖toSource x‖ ^ 2 = (1/4 : ℝ) * ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  simp [toSource, inputSlot, lieIndex]
  ring

/-- The homogeneous frame multiplies the Euclidean norm square by `|q|^2`. -/
theorem frame_norm_sq (q : Space) (v : V) :
    ‖frame 1 q v‖ ^ 2 = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  simp [frame, gamma1, gamma2]
  ring

/-- `U(p)` is an isometry of the 24-dimensional fibre on the unit sphere. -/
theorem U_norm_sq (p : Sphere) (v : V) : ‖frame 1 p.val v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [frame_norm_sq, sphere_squares, one_mul]

/-- Pointwise polar identity: `|cylinder X z p|^2 = (exp z / 4) |realize X (exp z p)|^2`,
for EVERY `X : E3`, `z`, `p` (literal representative; no a.e. step). -/
theorem cylinder_norm_sq (X : E3) (z : ℝ) (p : Sphere) :
    ‖cylinder X z p‖ ^ 2 =
      Real.exp z / 4 * ‖realize X (fun i => Real.exp z * p.val i)‖ ^ 2 := by
  have hz : Real.exp (z/2) ^ 2 = Real.exp z := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [cylinder, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hz, U_norm_sq,
    toSource_norm_sq]
  ring

/-- The bump used to test the literal `weakDerivative` predicate on `Ioi z0`. -/
def testBump (z0 : ℝ) : ContDiffBump (z0 + 2) := ⟨1/2, 1, by norm_num, by norm_num⟩

theorem testBump_tsupport (z0 : ℝ) : tsupport (testBump z0) ⊆ Ioi z0 := by
  rw [ContDiffBump.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq] at hx
  have h1 : (testBump z0).rOut = 1 := rfl
  rw [h1] at hx
  have := (abs_le.mp hx).1
  simp only [mem_Ioi]
  linarith

/-- Wrong weak derivative is a non-member: the zero path has no nonzero constant
weak derivative. A discriminator for the literal 796 `weakDerivative`. -/
theorem weakDerivative_zero_const_eq_zero (z0 : ℝ) (c : KWKerRealDomain722.LS)
    (h : weakDerivative z0 (fun _ => 0) (fun _ => c)) : c = 0 := by
  have hpos : 0 < ∫ z, testBump z0 z := (testBump z0).integral_pos
  have hw := h (testBump z0) (testBump z0).contDiff (testBump z0).hasCompactSupport
    (testBump_tsupport z0)
  simp only [map_zero, smul_zero, integral_zero, integral_smul_const] at hw
  have h2 : (∫ z, testBump z0 z) • c = 0 := by
    rw [← neg_eq_zero, ← hw]
  exact (smul_eq_zero.mp h2).resolve_left hpos.ne'

end KerRealOriginalCylinderExecution1161

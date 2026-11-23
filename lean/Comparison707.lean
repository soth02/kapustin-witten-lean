import Main702
import Main686
import HBarL1b680
set_option autoImplicit false
namespace KWHBar707
open KWCoordinateLaplacian KWTargetApproximation KWMinimumTarget KWScalarEnd124
open KWHBarL1b680

theorem exp_barrier (p : Point) (z : ℝ) (hy : 0 < p.2.2) :
    Real.exp (-2 * (u2 p.1 p.2.1 p.2.2 + z)) = Real.exp (-2*z) / f p ^ 2 := by
  have hf : 0 < f p := by dsimp [f, rho2]; positivity
  rw [mul_add, Real.exp_add, f_u2]
  have he : Real.exp (-2 * Real.log (f p)) = 1 / f p ^ 2 := by
    rw [show -2 * Real.log (f p) = -(Real.log (f p) + Real.log (f p)) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log hf]
    ring
  rw [he]
  ring

theorem residual_signs (d : Data) (C : ℝ) (ha : 0 < d.a) (hC : 4*d.a ≤ C)
    (p : Point) (hy : 0 < p.2.2) (hr : 4*d.a ≤ rad p.1 p.2.1 p.2.2) :
    scalarResidual (q d) (fun q => u2 q.1 q.2.1 q.2.2 + g d.a C q) p ≤ 0 ∧
    0 ≤ scalarResidual (q d) (fun q => u2 q.1 q.2.1 q.2.2 - g d.a C q) p := by
  have hr0 : 0 < rad p.1 p.2.1 p.2.2 := by linarith
  have hplus := plus_sign d C ha hC p hy hr
  have hminus := minus_sign d C ha hC p hy hr
  have hf : p.2.2*(p.1^2+p.2.1^2)+4*p.2.2^3/3 = f p := by dsimp [f,rho2]; ring
  have hp := KWHBarASM702.l1a_lap_vplus d.a C p hy hr0
  have hm := KWHBarASM702.l1a_lap_vminus d.a C p hy hr0
  change laplacian (fun q => u2 q.1 q.2.1 q.2.2 + g d.a C q) p = _ at hp
  change laplacian (fun q => u2 q.1 q.2.1 q.2.2 - g d.a C q) p = _ at hm
  rw [hf] at hp hm
  constructor
  · unfold scalarResidual
    rw [hp, exp_barrier p (g d.a C p) hy]
    dsimp [rho2] at hplus
    convert hplus using 1 <;> ring
  · unfold scalarResidual
    dsimp only
    rw [hm, show u2 p.1 p.2.1 p.2.2 - g d.a C p = u2 p.1 p.2.1 p.2.2 + (-g d.a C p) by ring,
      exp_barrier p (-g d.a C p) hy]
    have he : -2 * -g d.a C p = 2 * g d.a C p := by ring
    rw [he]
    dsimp [rho2] at hminus
    convert hminus using 1 <;> ring

theorem compare_plus {U v Q : Point → ℝ} {p : Point}
    (hU : SliceRegular U p) (hv : SliceRegular v p)
    (hQ : 0 ≤ Q p) (hS : scalarResidual Q U p = 0)
    (hvS : scalarResidual Q v p ≤ 0) (h : v p < U p) :
    SliceRegular (fun q => U q - v q) p ∧ 0 ≤ laplacian (fun q => U q - v q) p := by
  refine ⟨sliceRegular_sub hU hv, ?_⟩
  rw [laplacian_sub hU hv]
  have he : Real.exp (-2 * U p) ≤ Real.exp (-2 * v p) := Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left he hQ
  unfold scalarResidual at hS hvS
  linarith

theorem compare_minus {U v Q : Point → ℝ} {p : Point}
    (hU : SliceRegular U p) (hv : SliceRegular v p)
    (hQ : 0 ≤ Q p) (hS : scalarResidual Q U p = 0)
    (hvS : 0 ≤ scalarResidual Q v p) (h : U p < v p) :
    SliceRegular (fun q => v q - U q) p ∧ 0 ≤ laplacian (fun q => v q - U q) p := by
  refine ⟨sliceRegular_sub hv hU, ?_⟩
  rw [laplacian_sub hv hU]
  have he : Real.exp (-2 * v p) ≤ Real.exp (-2 * U p) := Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left he hQ
  unfold scalarResidual at hS hvS
  linarith
end KWHBar707

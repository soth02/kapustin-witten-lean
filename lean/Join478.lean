import Scalar478
import Transfer474
set_option autoImplicit false
noncomputable section
namespace KWP6Knot478
open KWCoordinateLaplacian KWEnergyStepC3AK083N361 KWEnergyStepC3PtDiff402

-- The exact equation P5-458; no inequality or P6 guard is hidden here.
noncomputable def KnotFrameEq : Prop :=
  ∀ d : KWTargetApproximation.Data, 0 < d.a →
    KWMinimumTarget.ScalarSmooth d → KWMinimumTarget.S1 d →
    ∀ j : Fin 2, ∀ q : Point, 0 < q.2.2 →
      q.2.2^2 * laplacian (hKnot d j) q =
        (‖zeta (KWTargetApproximation.center d j) q‖^2 /
          (Rp (KWTargetApproximation.center d j) q)^2) *
        (1 - ‖(1:ℂ) + zeta (KWTargetApproximation.center d j) q /
          ((2 * KWTargetApproximation.center d j : ℝ) : ℂ)‖^2 *
          Real.exp (-2 * hKnot d j q))

theorem p6Knot_all (hframe : KnotFrameEq) : ∀ d, KWNamed454.P6Knot d := by
  intro d ha hS j dp eta hdp hdpa heta hguard hF q hy hR
  let p := KWTargetApproximation.center d j
  let R := Rp p q
  have hRpos : 0 < R := lt_of_lt_of_le hy (KWAssembly474.y_le_Rp474 p q hy)
  have hA : 0 < 2*d.a := by linarith
  have hz := KWAssembly474.norm_zeta_le_Rp474 p q
  have hcn : ‖((2*p:ℝ):ℂ)‖ = 2*d.a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num
    exact KWAssembly474.center_abs474 d j ha
  have hr0 : 0 ≤ R/(2*d.a) := div_nonneg hRpos.le hA.le
  have hr1 : R/(2*d.a) ≤ 1/4 := by
    rw [div_le_iff₀ hA]
    change Rp p q ≤ _
    linarith
  have hv : ‖zeta p q / ((2*p:ℝ):ℂ)‖ ≤ R/(2*d.a) := by
    rw [norm_div, hcn]
    exact div_le_div_of_nonneg_right hz hA.le
  have hb0 : 0 ≤ ‖zeta p q‖^2/R^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb1 : ‖zeta p q‖^2/R^2 ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hRpos)).mpr
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hh : |hKnot d j q| ≤ 1/2 :=
    (KWAssembly474.hKnot_C0_474 d j dp eta ha hS hdp hdpa heta hguard hF q hy hR).trans hguard
  have hp6 := scalar_p6 (hKnot d j q) (‖zeta p q‖^2/R^2)
    (R/(2*d.a)) (zeta p q / ((2*p:ℝ):ℂ)) hh hb0 hb1 hr0 hr1 hv
  have hf := hframe d ha hS.1 hS.2.1 j q hy
  have he : q.2.2^2 * |laplacian (hKnot d j) q| =
      |q.2.2^2 * laplacian (hKnot d j) q| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg q.2.2)]
  rw [he, hf]
  convert hp6 using 1 <;> dsimp [p, R] <;> ring

-- The conclusion includes the axis: no zeta != 0 premise is introduced.
theorem frame_axis (hframe : KnotFrameEq) (d : KWTargetApproximation.Data)
    (ha : 0 < d.a) (hs : KWMinimumTarget.ScalarSmooth d) (h1 : KWMinimumTarget.S1 d)
    (j : Fin 2) (q : Point) (hy : 0 < q.2.2)
    (hz : zeta (KWTargetApproximation.center d j) q = 0) :
    laplacian (hKnot d j) q = 0 := by
  have hf := hframe d ha hs h1 j q hy
  rw [hz] at hf
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul] at hf
  exact (mul_eq_zero.mp hf).resolve_left (ne_of_gt (sq_pos_of_pos hy))
end KWP6Knot478

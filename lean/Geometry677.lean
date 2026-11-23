import Split677
set_option autoImplicit false
noncomputable section
namespace KWHBar677
open KWCoordinateLaplacian KWTargetApproximation KWMinimumTarget KWScalarEnd124
open Filter Set
open scoped Topology

theorem boundaryModulus_formula (d : Data) (q : BoundaryPoint) :
    boundaryModulus d q = Real.sqrt ((q 1 ^ 2 - q 2 ^ 2 - d.a ^ 2)^2 + (2 * q 1 * q 2)^2) := by
  unfold boundaryModulus Pr KWTargetApproximation.Pi KWScalarCoordinateBridge.polyRe
    KWScalarCoordinateBridge.polyIm KWComplexRootPotential.polynomial roots
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  simp [KWComplexRootPotential.factor, extendPoint, Complex.mul_re, Complex.mul_im]
  congr 1
  ring

theorem boundaryModulus_continuous (d : Data) : Continuous (boundaryModulus d) := by
  change Continuous (fun q => boundaryModulus d q)
  simp_rw [boundaryModulus_formula]
  fun_prop

theorem boundaryModulus_bounds (d : Data) (q : BoundaryPoint)
    (ht : d.a ^ 2 < q 1 ^ 2 + q 2 ^ 2) :
    q 1 ^ 2 + q 2 ^ 2 - d.a ^ 2 ≤ boundaryModulus d q ∧
    boundaryModulus d q ≤ q 1 ^ 2 + q 2 ^ 2 + d.a ^ 2 := by
  rw [boundaryModulus_formula]
  have he : (q 1 ^ 2 - q 2 ^ 2 - d.a ^ 2)^2 + (2 * q 1 * q 2)^2 =
      (q 1 ^ 2 + q 2 ^ 2 - d.a ^ 2)^2 + 4 * d.a ^ 2 * q 2 ^ 2 := by ring
  have hn : 0 ≤ (q 1 ^ 2 - q 2 ^ 2 - d.a ^ 2)^2 + (2 * q 1 * q 2)^2 := by positivity
  have hs := Real.sq_sqrt hn
  have hp := Real.sqrt_nonneg ((q 1 ^ 2 - q 2 ^ 2 - d.a ^ 2)^2 + (2 * q 1 * q 2)^2)
  constructor
  · nlinarith [sq_nonneg (d.a * q 2)]
  · nlinarith [sq_nonneg (d.a * q 1), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg d.a]

theorem log_ratio_bound (t e b : ℝ) (ht : 0 < t) (he : 0 ≤ e)
    (het : 2 * e < t) (hlo : t - e ≤ b) (hhi : b ≤ t + e) :
    |Real.log b - Real.log t| ≤ 2 * e / t := by
  have hb : 0 < b := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hb ht)
  have h2 := Real.log_le_sub_one_of_pos (div_pos ht hb)
  rw [Real.log_div hb.ne' ht.ne'] at h1
  rw [Real.log_div ht.ne' hb.ne'] at h2
  have hu : b / t - 1 ≤ 2 * e / t := by
    apply (le_div_iff₀ ht).2
    have hd : b / t * t = b := div_mul_cancel₀ b ht.ne'
    nlinarith
  have hl : t / b - 1 ≤ 2 * e / t := by
    apply (le_div_iff₀ ht).2
    have hbt : 0 < b * t := mul_pos hb ht
    have hh : t * (t - b) ≤ 2 * e * b := by nlinarith
    apply (mul_le_mul_right hb).mp
    field_simp
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem planar_log_bound (d : Data) (q : Point) (ha : 0 < d.a)
    (hy : q.2.2 = 0) (hr : 4 * d.a < rad q.1 q.2.1 q.2.2) :
    |Real.log (boundaryModulus d ![0,q.1,q.2.1]) - Real.log (q.1^2+q.2.1^2)| ≤
      2 * d.a^2 / rad q.1 q.2.1 q.2.2 ^ 2 := by
  have hr0 : 0 < rad q.1 q.2.1 q.2.2 := by linarith
  have hs := rad_sq q.1 q.2.1 q.2.2
  have hy2 : q.2.2 ^ 2 = 0 := by rw [hy]; norm_num
  rw [hy2, add_zero] at hs
  have ht : 2 * d.a^2 < q.1^2+q.2.1^2 := by nlinarith
  have hb := boundaryModulus_bounds d ![0,q.1,q.2.1] (by dsimp; nlinarith)
  dsimp at hb
  rw [hs]
  exact log_ratio_bound _ _ _ (by nlinarith) (sq_nonneg _) ht hb.1 hb.2

theorem planar_margin (a C r : ℝ) (ha : 0 < a) (hC : 2 * a ≤ C) (hr : 4 * a < r) :
    2 * a^2 / r^2 < C / r - 3 * a^2 / r^2 := by
  have hr0 : 0 < r := by linarith
  have hc : 5 * a^2 < C * r := by nlinarith [mul_le_mul_of_nonneg_right hC hr0.le]
  have he : C / r - 3 * a^2 / r^2 - 2 * a^2 / r^2 = (C*r-5*a^2)/r^2 := by
    field_simp
    ring
  have hh : 0 < (C*r-5*a^2)/r^2 := div_pos (by linarith) (sq_pos_of_pos hr0)
  rw [← he] at hh
  linarith

end KWHBar677

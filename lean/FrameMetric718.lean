import RadialFrame718

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialBind718
open KWKerRealSourceBindCore717
open scoped InnerProductSpace RealInnerProductSpace

theorem gamma1_skew (v w : V) : ⟪gamma1 v, w⟫_ℝ = -⟪v, gamma1 w⟫_ℝ := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, gamma1]
  <;> ring

theorem gamma2_skew (v w : V) : ⟪gamma2 v, w⟫_ℝ = -⟪v, gamma2 w⟫_ℝ := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, gamma2]
  <;> ring

theorem frame_transpose (q : Space) (v w : V) :
    ⟪frame 1 q v, w⟫_ℝ = ⟪v, frame (-1) q w⟫_ℝ := by
  simp only [frame, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, gamma1_skew, gamma2_skew]
  ring

/-- U is orthogonal for the fixed 24-dimensional Euclidean source metric.
This is pointwise orthogonality, not unitarity of the covariant H norm.
Taubes p24, paragraph immediately following II.4.4. -/
theorem U_preserves_inner (p : Sphere) (v w : V) :
    ⟪U p v, U p w⟫_ℝ = ⟪v,w⟫_ℝ := by
  change ⟪frame 1 p.val v, U p w⟫_ℝ = _
  rw [frame_transpose]
  change ⟪v, Uinv p (U p w)⟫_ℝ = _
  rw [Uinv_U]

theorem U_preserves_norm (p : Sphere) (v : V) : ‖U p v‖ = ‖v‖ := by
  have h := U_preserves_inner p v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (U p v), norm_nonneg v]

end KWKerRealRadialBind718

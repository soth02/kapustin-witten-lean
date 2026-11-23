import Input1CoreSymmetry1538
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1CoreSymmetry1538

theorem U_add (p : Sphere) (v w : V) : U p (v+w) = U p v + U p w := by
  simp only [U, frame, map_add, smul_add]
  module
theorem U_smul (p : Sphere) (c : ℝ) (v : V) : U p (c • v) = c • U p v := by
  simp only [U, frame, map_smul]
  module
theorem U_sub (p : Sphere) (v w : V) : U p (v-w) = U p v - U p w := by
  simp only [sub_eq_add_neg, ← neg_one_smul ℝ w, U_add, U_smul]
  module
theorem U_plus_Uinv (p : Sphere) (v : V) : U p v + Uinv p v = (2*p.val 2) • v := by
  unfold U Uinv frame
  module

theorem derivative_frame (eta : Core) (p : Sphere) :
    nablaS (UinvCore eta) p 2 + gamma1 (nablaS (UinvCore eta) p 0) +
      gamma2 (nablaS (UinvCore eta) p 1) =
    Uinv p (nablaS eta p 2) + gamma1 (Uinv p (nablaS eta p 0)) +
      gamma2 (Uinv p (nablaS eta p 1)) + 2 • eta.val p := by
  simp only [Input1FrameDifferential027.UinvCore_nablaS, map_add]
  have h := frame_sum p (eta.val p)
  linear_combination (norm := module) h

theorem tangent_frame (eta : Core) (p : Sphere) :
    U p (gamma1 (nablaS eta p 0) + gamma2 (nablaS eta p 1) - nablaS eta p 2) =
      Uinv p (nablaS eta p 2) + gamma1 (Uinv p (nablaS eta p 0)) +
      gamma2 (Uinv p (nablaS eta p 1)) := by
  have h0 := (frame_clifford p (nablaS eta p 0)).1
  have h1 := (frame_clifford p (nablaS eta p 1)).2
  have h2 := U_plus_Uinv p (nablaS eta p 2)
  have ht := Input1FrameDifferential027.nablaS_tangent_contraction eta p
  simp [Fin.sum_univ_succ] at ht
  simp only [U_sub, U_add]
  linear_combination (norm := module) h0 + h1 - h2 - 2 • ht

theorem full_frame (eta : Core) (p : Sphere) :
    nablaS (UinvCore eta) p 2 + gamma1 (nablaS (UinvCore eta) p 0) +
      gamma2 (nablaS (UinvCore eta) p 1) =
    U p (gamma1 (nablaS eta p 0) + gamma2 (nablaS eta p 1) - nablaS eta p 2 +
      (2*p.val 2) • eta.val p - (2*p.val 0) • gamma1 (eta.val p) -
      (2*p.val 1) • gamma2 (eta.val p)) := by
  rw [derivative_frame]
  rw [U_sub, U_sub, U_add, tangent_frame]
  simp only [U_smul]
  have hc := frame_curvature p (eta.val p)
  linear_combination (norm := module) -hc

theorem derivative_pairing (xi eta : Core) (p : Sphere) :
    ⟪nablaS (UinvCore xi) p 2 + gamma1 (nablaS (UinvCore xi) p 0) +
      gamma2 (nablaS (UinvCore xi) p 1), eta.val p⟫_ℝ -
    ⟪xi.val p, nablaS (UinvCore eta) p 2 + gamma1 (nablaS (UinvCore eta) p 0) +
      gamma2 (nablaS (UinvCore eta) p 1)⟫_ℝ =
    (⟪nablaS (UinvCore xi) p 2, eta.val p⟫_ℝ +
      ⟪Uinv p (xi.val p), nablaS eta p 2⟫_ℝ -
      2 * (p.val 2 * ⟪Uinv p (xi.val p), eta.val p⟫_ℝ)) -
    (⟪nablaS (UinvCore xi) p 0, gamma1 (eta.val p)⟫_ℝ +
      ⟪Uinv p (xi.val p), gamma1 (nablaS eta p 0)⟫_ℝ -
      2 * (p.val 0 * ⟪Uinv p (xi.val p), gamma1 (eta.val p)⟫_ℝ)) -
    (⟪nablaS (UinvCore xi) p 1, gamma2 (eta.val p)⟫_ℝ +
      ⟪Uinv p (xi.val p), gamma2 (nablaS eta p 1)⟫_ℝ -
      2 * (p.val 1 * ⟪Uinv p (xi.val p), gamma2 (eta.val p)⟫_ℝ)) := by
  rw [full_frame eta p, ← Input1FrameAlgebra027.Uinv_adjoint]
  have h0 := Input1FrameAlgebra027.gamma_skew 0 (nablaS (UinvCore xi) p 0) (eta.val p)
  have h1 := Input1FrameAlgebra027.gamma_skew 1 (nablaS (UinvCore xi) p 1) (eta.val p)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_right]
  rw [h0, h1]
  ring

end Input1CoreSymmetry1538

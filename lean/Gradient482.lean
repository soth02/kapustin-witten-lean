import Ident482
set_option autoImplicit false
noncomputable section
namespace KWIdent482
open KWCoordinateLaplacian KWNamed454 KWP7Ball459

noncomputable def coordEquiv : Space ≃L[ℝ] Point :=
  LinearEquiv.toContinuousLinearEquiv
    { coords.toLinearMap with
      invFun := vec
      left_inv := vec_coords
      right_inv := coords_vec }

theorem slice_derivs (f : Point → ℝ) (q : Point) (hf : DifferentiableAt ℝ f q) :
    deriv (xSlice f q) q.1 = fderiv ℝ f q (1,0,0) ∧
    deriv (wSlice f q) q.2.1 = fderiv ℝ f q (0,1,0) ∧
    deriv (ySlice f q) q.2.2 = fderiv ℝ f q (0,0,1) := by
  constructor
  · exact (hf.hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 (q.2.1,q.2.2)))).deriv
  constructor
  · exact (hf.hasFDerivAt.comp_hasDerivAt q.2.1
      ((hasDerivAt_const q.2.1 q.1).prodMk
        ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2)))).deriv
  · exact (hf.hasFDerivAt.comp_hasDerivAt q.2.2
      ((hasDerivAt_const q.2.2 q.1).prodMk
        ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2)))).deriv

theorem norm_comp_coords (D : Point →L[ℝ] ℝ) :
    ‖D.comp coords‖ = ‖vec (D (1,0,0), D (0,1,0), D (0,0,1))‖ := by
  have he : D.comp coords = innerSL ℝ (vec (D (1,0,0), D (0,1,0), D (0,0,1))) := by
    ext x
    have hx : coords x = x 0 • (1,0,0) + x 1 • (0,1,0) + x 2 • (0,0,1) := by
      ext <;> simp [coords] <;> ring
    rw [ContinuousLinearMap.comp_apply, hx, map_add, map_add, map_smul, map_smul, map_smul]
    simp [innerSL_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_succ, vec, mul_comm, add_assoc]
  rw [he, innerSL_apply_norm]

theorem egrad_ident (f : Point → ℝ) (q : Point) (U : Set Point)
    (hU : IsOpen U) (hq : q ∈ U) (hf : ContDiffOn ℝ 2 f U) :
    ‖fderiv ℝ (f ∘ coords) (vec q)‖ = egrad f q := by
  have hd : DifferentiableAt ℝ f q := (hf.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)
  rw [fderiv_comp (vec q) (by simpa only [coords_vec] using hd) coords.differentiableAt]
  rw [coords.fderiv, coords_vec, norm_comp_coords, egrad_eq_norm]
  obtain ⟨hx, hw, hy⟩ := slice_derivs f q hd
  rw [hx, hw, hy]
end KWIdent482

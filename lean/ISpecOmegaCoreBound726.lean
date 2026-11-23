import ISpecOmegaBound722
set_option autoImplicit false
noncomputable section
namespace KWKerRealISpecOmegaCoreBound726
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWKerRealISpecOmegaBound722
open MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

theorem omegaL2_sq_prebound (xi : Core) :
    ‖omegaL2 xi‖ ^ 2 ≤ 6 * (energy2 (UinvCore xi) + 11 * hardy2 xi) := by
  rw [omegaL2_norm_sq]
  have hi := energy2_integrable (UinvCore xi)
  have hh := (hardy2_integrable xi).const_mul 11
  have hb : Integrable (fun p : Sphere => 6 *
      ((∑ i : Fin 3, ‖nablaS (UinvCore xi) p i‖ ^ 2) +
        11 * ‖(tau p)⁻¹ • xi.val p‖ ^ 2)) area := (hi.add hh).const_mul 6
  have hm := integral_mono (omega_sq_integrable xi) hb (Omega_sq_bound xi)
  calc
    _ ≤ _ := hm
    _ = _ := by
      rw [integral_const_mul, integral_add hi hh, integral_const_mul]
      rfl

theorem frame_diagonalAd (q : Space) (a : Space) (v : V) :
    frame (-1) q (diagonalAd a v) = diagonalAd a (frame (-1) q v) := by
  ext ⟨k,j⟩
  fin_cases k <;> fin_cases j <;>
    simp [frame, gamma1, gamma2, diagonalAd, taubesBracket] <;> ring

theorem frame_fderiv {F : Space → V} (hF : ContDiff ℝ ∞ F)
    (q v : Space) :
    fderiv ℝ (fun q => frame (-1) q (F q)) q v =
      frame (-1) v (F q) + frame (-1) q (fderiv ℝ F q v) := by
  have hc (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := q)
  have hd := (hF.differentiable (by simp) q).hasFDerivAt
  have h0 := (hc 2).smul hd
  have h1 := ((hc 0).const_mul (-1)).smul (gamma1.hasFDerivAt.comp q hd)
  have h2 := ((hc 1).const_mul (-1)).smul (gamma2.hasFDerivAt.comp q hd)
  have he := congrArg (fun L : Space →L[ℝ] V => L v) ((h0.add h1 |>.add h2).fderiv)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply] at he
  calc
    _ = q 2 • (fderiv ℝ F q v) + v 2 • F q +
        ((-1 * q 0) • gamma1 (fderiv ℝ F q v) +
          (-1 * v 0) • gamma1 (F q)) +
        ((-1 * q 1) • gamma2 (fderiv ℝ F q v) +
          (-1 * v 1) • gamma2 (F q)) := he
    _ = _ := by simp only [frame]; abel

theorem nablaS_UinvCore (xi : Core) (p : Sphere) (i : Fin 3) :
    nablaS (UinvCore xi) p i =
      frame (-1) (tangentProjection p (sigma i)) (xi.val p) +
        Uinv p (nablaS xi p i) := by
  rw [nablaS_with_any_extension (UinvCore xi)
    (frame_smooth (-1) (ambientExtension_smooth xi))
    (fun q => by simp only [ambientExtension_restrict]; rfl)]
  rw [frame_fderiv (ambientExtension_smooth xi), ambientExtension_restrict]
  change _ + diagonalAd _ (frame (-1) p.val (xi.val p)) = _
  rw [← frame_diagonalAd]
  simp only [Uinv, nablaS, frame, map_add, smul_add]
  abel

theorem tangentProjection_norm_sq (p : Sphere) (i : Fin 3) :
    ‖tangentProjection p (sigma i)‖ ^ 2 = 1 - p.val i ^ 2 := by
  have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  rw [tangentProjection, norm_sub_sq_real, norm_smul, real_inner_smul_right]
  simp [sigma, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    hn, sq_abs]
  <;> ring

theorem tangentProjection_sum_sq (p : Sphere) :
    (∑ i : Fin 3, ‖tangentProjection p (sigma i)‖ ^ 2) = 2 := by
  simp only [tangentProjection_norm_sq, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Finset.sum_empty, add_zero]
  change (1 - p.val 0 ^ 2) + ((1 - p.val 1 ^ 2) + (1 - p.val 2 ^ 2)) = 2
  have h := sphere_squares p
  linarith

theorem frame_derivative_sum_sq (p : Sphere) (v : V) :
    (∑ i : Fin 3, ‖frame (-1) (tangentProjection p (sigma i)) v‖ ^ 2) =
      2 * ‖v‖ ^ 2 := by
  have he (q : Space) : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = ‖q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp [PiLp.inner_apply, Fin.sum_univ_succ]
    <;> ring
  simp only [frame_inv_norm_sq, he, ← Finset.sum_mul, tangentProjection_sum_sq]

theorem norm_add_sq_le (a b : V) : ‖a+b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  calc
    _ ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    _ ≤ _ := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem nablaS_UinvCore_sum_sq (xi : Core) (p : Sphere) :
    (∑ i : Fin 3, ‖nablaS (UinvCore xi) p i‖ ^ 2) ≤
      2 * (∑ i : Fin 3, ‖nablaS xi p i‖ ^ 2) + 12 * ‖xi.val p‖ ^ 2 := by
  have hb : (∑ i : Fin 3, ‖nablaS (UinvCore xi) p i‖ ^ 2) ≤
      ∑ i : Fin 3, (2 * ‖frame (-1) (tangentProjection p (sigma i)) (xi.val p)‖ ^ 2 +
        2 * ‖nablaS xi p i‖ ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    rw [nablaS_UinvCore]
    simpa only [Uinv_preserves_norm] using
      norm_add_sq_le (frame (-1) (tangentProjection p (sigma i)) (xi.val p))
        (Uinv p (nablaS xi p i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    frame_derivative_sum_sq] at hb
  nlinarith [sq_nonneg ‖xi.val p‖]

theorem energy2_UinvCore_bound (xi : Core) :
    energy2 (UinvCore xi) ≤ 2 * energy2 xi + 12 * mass2 xi := by
  have hi := energy2_integrable xi
  have hm := mass2_integrable xi
  have hb := integral_mono (energy2_integrable (UinvCore xi))
    ((hi.const_mul 2).add (hm.const_mul 12)) (nablaS_UinvCore_sum_sq xi)
  change (∫ p : Sphere, ∑ i : Fin 3, ‖nablaS (UinvCore xi) p i‖ ^ 2 ∂area) ≤
    ∫ p : Sphere, 2 * (∑ i : Fin 3, ‖nablaS xi p i‖ ^ 2) + 12 * ‖xi.val p‖ ^ 2 ∂area at hb
  rw [integral_add (hi.const_mul 2) (hm.const_mul 12), integral_const_mul,
    integral_const_mul] at hb
  exact hb

theorem omegaL2_core_bound (h : IAngular) (xi : Core) :
    ‖omegaL2 xi‖ ^ 2 ≤ 276 * (energy2 xi + mass2 xi) := by
  have hp := omegaL2_sq_prebound xi
  have hu := energy2_UinvCore_bound xi
  have hh := (h xi).2
  have hm := mass2_nonneg xi
  linarith

end KWKerRealISpecOmegaCoreBound726

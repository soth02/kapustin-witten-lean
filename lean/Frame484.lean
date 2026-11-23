import Regular484
import Join478
set_option autoImplicit false
open KWCoordinateLaplacian KWEnergyStepC3AK083N361 KWEnergyStepC3PtDiff402
namespace KWKnotFrame484
noncomputable def ModelLogLaplacian : Prop :=
  ∀ a c : ℝ, 0 < a → ∀ q : Point, 0 < q.2.2 →
    laplacian (fun p => Real.log (2*a*p.2.2*Rp c p)) q =
      -(1/q.2.2^2) + 1/(Rp c q)^2
 theorem knotFrameEq_of_model (hm : ModelLogLaplacian) : KWP6Knot478.KnotFrameEq := by
  intro d ha hs h1 j q hy
  let c := KWTargetApproximation.center d j
  let R := Rp c q
  have hR : 0 < R := lt_of_lt_of_le hy (KWAssembly474.y_le_Rp474 c q hy)
  have hca : |c| = d.a := KWAssembly474.center_abs474 d j ha
  have hc : c ≠ 0 := by intro he; rw [he, abs_zero] at hca; linarith
  have hcn : ‖((2*c:ℝ):ℂ)‖ = 2*d.a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hca]
    norm_num
  have hn : (1:ℂ) + zeta c q / ((2*c:ℝ):ℂ) =
      (zc q + (c:ℂ)) / ((2*c:ℝ):ℂ) := by
    have hcc : ((2*c:ℝ):ℂ) ≠ 0 := by exact_mod_cast (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hc)
    apply (eq_div_iff hcc).mpr
    rw [add_mul, div_mul_cancel₀ _ hcc, one_mul]
    apply Complex.ext <;> simp [zeta, zc] <;> ring
  have hnorm : ‖(1:ℂ) + zeta c q / ((2*c:ℝ):ℂ)‖^2 =
      ‖zc q + (c:ℂ)‖^2 / (2*d.a)^2 := by rw [hn, norm_div, hcn, div_pow]
  have hA : 0 < 2*d.a*q.2.2*R := by positivity
  have he : Real.exp (-2*hKnot d j q) =
      Real.exp (-2*d.scalar q) * (2*d.a*q.2.2*R)^2 := by
    unfold hKnot
    change Real.exp (-2*(d.scalar q - Real.log (2*d.a*q.2.2*R))) = _
    rw [show -2*(d.scalar q - Real.log (2*d.a*q.2.2*R)) =
      -2*d.scalar q + (Real.log (2*d.a*q.2.2*R) + Real.log (2*d.a*q.2.2*R)) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hA]
    ring
  have hR2 : R^2 = ‖zeta c q‖^2 + q.2.2^2 := by
    dsimp [R, Rp]
    rw [Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)), Complex.normSq_eq_norm_sq]
  rw [KWP6Knot478.laplacian_hKnot_sub d j q (scalar_regular d hs q hy)
      (model_regular d.a c ha q hy), hm d.a c ha q hy,
    KWP6Knot478.s1_at d h1 q hy, KWP6Knot478.potential_centered d j q]
  change q.2.2^2 * (-(‖zeta c q‖^2 * ‖zc q + (c:ℂ)‖^2) * Real.exp (-2*d.scalar q) -
    (-(1/q.2.2^2) + 1/R^2)) = _
  rw [hnorm, he]
  field_simp
  nlinarith [hR2]
 theorem p6Knot_all_uncond (hm : ModelLogLaplacian) : ∀ d, KWNamed454.P6Knot d :=
   KWP6Knot478.p6Knot_all (knotFrameEq_of_model hm)
end KWKnotFrame484

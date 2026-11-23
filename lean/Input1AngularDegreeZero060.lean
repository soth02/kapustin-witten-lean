import ISpecIntertwine721
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWKerRealISpec721
namespace Input1AngularDegreeZero060

theorem normalize_scale (c : ℝ) (hc : 0 < c) (x : Space) :
    ‖c • x‖⁻¹ • (c • x) = ‖x‖⁻¹ • x := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
  congr 1
  calc
    c⁻¹ * ‖x‖⁻¹ * c = (c⁻¹ * c) * ‖x‖⁻¹ := by ring
    _ = ‖x‖⁻¹ := by rw [inv_mul_cancel₀ hc.ne', one_mul]

theorem normalized_differentiable (G : Space → V) (hG : Differentiable ℝ G)
    (x : Space) (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : Space => G (‖y‖⁻¹ • y)) x := by
  exact (hG _).comp x (((differentiableAt_id.norm ℝ hx).inv
    (norm_ne_zero_iff.mpr hx)).smul differentiableAt_id)

theorem normalized_derivative_scale (G : Space → V) (hG : Differentiable ℝ G)
    (c : ℝ) (hc : 0 < c) (x : Space) (hx : x ≠ 0) (v : Space) :
    fderiv ℝ (fun y : Space => G (‖y‖⁻¹ • y)) x v =
      c • fderiv ℝ (fun y : Space => G (‖y‖⁻¹ • y)) (c • x) v := by
  let h := fun y : Space => G (‖y‖⁻¹ • y)
  have he : (fun y : Space => h (c • y)) = h := by
    funext y
    exact congrArg G (normalize_scale c hc y)
  have hd := (normalized_differentiable G hG (c • x)
    (smul_ne_zero hc.ne' hx)).hasFDerivAt
  have hh := hd.comp x (c • ContinuousLinearMap.id ℝ Space).hasFDerivAt
  have hv := congrArg (fun L : Space →L[ℝ] V => L v) hh.fderiv
  change fderiv ℝ (fun y : Space => h (c • y)) x v = _ at hv
  rw [he] at hv
  simpa only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_smul] using hv

theorem tangent_scale (c : ℝ) (hc : 0 < c) (x : Space) (i : Fin 3) :
    radialTangent (c • x) i = radialTangent x i := by
  by_cases hx : x = 0
  · simp [hx, radialTangent]
  simp only [radialTangent, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
    PiLp.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  congr 1
  field_simp [hc.ne', norm_ne_zero_iff.mpr hx]
  <;> ring

theorem angularAtRadius_degree_zero (G : Space → V) (hG : Differentiable ℝ G)
    (q : Space) (hq : q ≠ 0) :
    angularAtRadius (fun x : Space => G (‖x‖⁻¹ • x)) q =
      angularAtRadius (fun x : Space => G (‖x‖⁻¹ • x)) (‖q‖⁻¹ • q) := by
  let R := ‖q‖
  have hR : 0 < R := norm_pos_iff.mpr hq
  let u := R⁻¹ • q
  have hu : ‖u‖ = 1 := by
    dsimp [u, R]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      inv_mul_cancel₀ hR.ne']
  let p : Sphere := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  have hqu : R • p.val = q := by
    change R • (R⁻¹ • q) = q
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hv : G (‖q‖⁻¹ • q) = G (‖u‖⁻¹ • u) := by
    rw [hu, inv_one, one_smul]
  have hc (i : Fin 3) : modelConnection q i = R⁻¹ • modelConnection u i := by
    have hh := connection_scale R hR p i
    rw [hqu] at hh
    rw [← hh, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hh (i : Fin 3) : modelHiggs q i = R⁻¹ • modelHiggs u i := by
    have ht := higgs_scale R hR p i
    rw [hqu] at ht
    rw [← ht, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hn (i : Fin 3) :
      nablaRadialTangent (fun x : Space => G (‖x‖⁻¹ • x)) q i =
        R⁻¹ • nablaRadialTangent (fun x : Space => G (‖x‖⁻¹ • x)) u i := by
    simp only [nablaRadialTangent]
    change fderiv ℝ (fun x : Space => G (‖x‖⁻¹ • x)) q (radialTangent q i) +
      diagonalAd (modelConnection q i) (G (‖q‖⁻¹ • q)) = _
    rw [normalized_derivative_scale G hG R⁻¹ (inv_pos.mpr hR) q hq,
      ← tangent_scale R⁻¹ (inv_pos.mpr hR) q i, hc, hv,
      diagonalAd_smul_left, smul_add]
  change angularAtRadius (fun x : Space => G (‖x‖⁻¹ • x)) q =
    angularAtRadius (fun x : Space => G (‖x‖⁻¹ • x)) u
  simp only [angularAtRadius, hn, hh, hv, diagonalAd_smul_left, map_smul,
    ← smul_add, smul_smul, hu]
  rw [show ‖q‖ * R⁻¹ = 1 from mul_inv_cancel₀ hR.ne']

end Input1AngularDegreeZero060

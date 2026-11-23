import RadialDerivative719
import RadialSlices719

set_option autoImplicit false
noncomputable section
namespace KWKerRealISpec721
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWKerRealRadialClose719
open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

theorem radius_norm (R : ℝ) (hR : 0 < R) (p : Sphere) : ‖R • p.val‖ = R := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR,
    mem_sphere_zero_iff_norm.mp p.property, mul_one]

theorem slice_Uinv (R : ℝ) (hR : 0 < R) (f : RadialTest) :
    sliceCore R hR (UinvTest f) = UinvCore (sliceCore R hR f) := by
  apply Subtype.ext
  funext p
  change Uinv2 f.val (R • p.val) = frame (-1) p.val (f.val (R • p.val))
  rw [Uinv2, radius_norm R hR, frame_smul_base, smul_smul,
    inv_mul_cancel₀ hR.ne', one_smul]

theorem projected_direction (R : ℝ) (hR : 0 < R) (p : Sphere) (i : Fin 3) :
    radialTangent (R • p.val) i = tangentProjection p (sigma i) := by
  have hi : @inner ℝ Space _ p.val (sigma i) = p.val i := by
    simp [sigma, EuclideanSpace.inner_single_right]
  rw [radialTangent, radius_norm R hR, tangentProjection, hi]
  simp only [PiLp.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  congr 1
  field_simp
  <;> ring

theorem scaled_slice_derivative (R : ℝ) (hR : 0 < R) (f : RadialTest)
    (p : Sphere) (v : Space) :
    fderiv ℝ (fun q : Space => f.val (R • q)) p.val v =
      R • fderiv ℝ f.val (R • p.val) v := by
  have h := ((f.property.1.differentiable (by simp) (R • p.val)).hasFDerivAt).comp
    p.val (R • ContinuousLinearMap.id ℝ Space).hasFDerivAt
  have he := congrArg (fun L : Space →L[ℝ] V => L v) h.fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_smul] using he

theorem modelQ_scale (R : ℝ) (q : Space) : modelQ (R • q) = R^2 * modelQ q := by
  simp only [modelQ, PiLp.smul_apply, smul_eq_mul]
  ring

theorem connection_scale (R : ℝ) (hR : 0 < R) (p : Sphere) (i : Fin 3) :
    R • modelConnection (R • p.val) i = modelConnection p.val i := by
  have hQ := (Q2_pos p).ne'
  have hq : modelQ p.val ≠ 0 := by rw [modelQ_on_sphere]; exact hQ
  fin_cases i <;> simp only [modelConnection, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
    PiLp.smul_apply, smul_eq_mul, modelQ_scale, smul_smul]
  all_goals congr 1 <;> field_simp <;> ring

theorem higgs_scale (R : ℝ) (hR : 0 < R) (p : Sphere) (i : Fin 3) :
    R • modelHiggs (R • p.val) i = modelHiggs p.val i := by
  have hq : modelQ p.val ≠ 0 := by rw [modelQ_on_sphere]; exact (Q2_pos p).ne'
  by_cases hp : p.val 2 = 0
  · ext j
    fin_cases i <;> fin_cases j <;>
      simp [modelHiggs, modelQ_scale, sigma, PiLp.smul_apply, smul_eq_mul, hp]
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [modelHiggs, modelQ_scale, sigma, PiLp.smul_apply, smul_eq_mul,
      smul_add, smul_sub, smul_smul, Fin.ext_iff] <;>
    (try split_ifs) <;> field_simp [hR.ne', hp, hq] <;> ring

theorem diagonalAd_smul_left (c : ℝ) (a : Space) (v : V) :
    diagonalAd (c • a) v = c • diagonalAd a v := by
  ext ⟨r,j⟩
  fin_cases j <;> simp [diagonalAd, taubesBracket] <;> ring

theorem nabla_slice (R : ℝ) (hR : 0 < R) (f : RadialTest) (p : Sphere) (i : Fin 3) :
    nablaS (sliceCore R hR f) p i =
      R • nablaRadialTangent f.val (R • p.val) i := by
  rw [nablaS_with_any_extension (sliceCore R hR f)
    (f.property.1.comp (contDiff_const.smul contDiff_id)) (fun _ => rfl)]
  change fderiv ℝ (fun q : Space => f.val (R • q)) p.val
    (tangentProjection p (sigma i)) +
    diagonalAd (connection p (tangentProjection p (sigma i))) (f.val (R • p.val)) = _
  rw [scaled_slice_derivative R hR, nablaRadialTangent,
    projected_direction R hR, smul_add, ← diagonalAd_smul_left,
    connection_scale R hR]
  congr 2
  rw [connection_source_restrict]
  simp only [connection, tangentProjection, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  ring

theorem angular_slice (R : ℝ) (hR : 0 < R) (f : RadialTest) (p : Sphere) :
    angularAtRadius f.val (R • p.val) = angularOriginal (sliceCore R hR f) p := by
  simp only [angularAtRadius, radius_norm R hR, angularOriginal,
    nabla_slice R hR, smul_add, map_smul]
  have hh (i : Fin 3) :
      R • diagonalAd (modelHiggs (R • p.val) i) (f.val (R • p.val)) =
        higgsAction (sliceCore R hR f) p i := by
    rw [← diagonalAd_smul_left, higgs_scale R hR]
    rw [higgsAction, modelHiggs_scaled, diagonalAd_balance]
    rfl
  simp only [← map_smul, hh]

theorem slice_Omega (R : ℝ) (hR : 0 < R) (f : RadialTest) :
    (sliceCore R hR (OmegaTest f)).val = Omega (sliceCore R hR f) := by
  funext p
  change angularAtRadius (Uinv2 f.val) (R • p.val) =
    angularOriginal (UinvCore (sliceCore R hR f)) p
  have h := angular_slice R hR (UinvTest f) p
  rw [slice_Uinv R hR f] at h
  exact h

theorem Omega_slice_isCore (R : ℝ) (hR : 0 < R) (f : RadialTest) :
    IsCore (Omega (sliceCore R hR f)) := by
  rw [← slice_Omega R hR f]
  exact (sliceCore R hR (OmegaTest f)).property

end KWKerRealISpec721

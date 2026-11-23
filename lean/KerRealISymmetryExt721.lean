import ISymmetrySource721

set_option autoImplicit false
noncomputable section
namespace KWKerRealISymmetryExt721
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWKerRealRadialClose719
open Set MeasureTheory Filter
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace

attribute [local instance] area_finite

theorem norm_scaled_sphere (R : ℝ) (hR : 0 < R) (p : Sphere) : ‖R • p.val‖ = R := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR,
    mem_sphere_zero_iff_norm.mp p.property, mul_one]

theorem tangent_scaled_sphere (R : ℝ) (hR : 0 < R) (p : Sphere) (i : Fin 3) :
    radialTangent (R • p.val) i = tangentProjection p (sigma i) := by
  rw [radialTangent, norm_scaled_sphere R hR p, tangentProjection,
    show ⟪p.val, sigma i⟫_ℝ = p.val i by simp [sigma, EuclideanSpace.inner_single_right]]
  simp only [PiLp.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  congr 1
  field_simp [hR.ne']
  ring

theorem modelQ_scaled (R : ℝ) (q : Space) : modelQ (R • q) = R^2 * modelQ q := by
  simp only [modelQ, PiLp.smul_apply, smul_eq_mul]
  ring

theorem connection_tangent (p : Sphere) (i : Fin 3) :
    connection p (tangentProjection p (sigma i)) = modelConnection p.val i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [connection, tangentProjection, sigma, EuclideanSpace.inner_single_right,
      modelConnection, modelQ_on_sphere, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  all_goals first | trivial | ring
  all_goals simp

theorem connection_scaled (R : ℝ) (hR : 0 < R) (p : Sphere) (i : Fin 3) :
    R • modelConnection (R • p.val) i = modelConnection p.val i := by
  have hQ : modelQ p.val ≠ 0 := by rw [modelQ_on_sphere]; exact (Q2_pos p).ne'
  fin_cases i <;> simp only [modelConnection, modelQ_scaled, PiLp.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  all_goals simp only [smul_smul]
  all_goals congr 1 <;> field_simp <;> ring

theorem higgs_scaled (R : ℝ) (hR : 0 < R) (p : Sphere) (hp : p ∈ upper) (i : Fin 3) :
    R • modelHiggs (R • p.val) i = modelHiggs p.val i := by
  have hQ : modelQ p.val ≠ 0 := by rw [modelQ_on_sphere]; exact (Q2_pos p).ne'
  have ht : p.val 2 ≠ 0 := ne_of_gt hp
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [modelHiggs, modelQ_scaled, sigma, PiLp.smul_apply, smul_eq_mul]
  all_goals field_simp [hR.ne', hQ, ht] <;> ring

theorem diagonalAd_smul_left (a : Space) (v : V) (c : ℝ) :
    diagonalAd (c • a) v = c • diagonalAd a v := by
  ext ⟨r,j⟩
  fin_cases j <;> simp [diagonalAd, taubesBracket] <;> ring

theorem slice_nabla (R : ℝ) (hR : 0 < R) (f : RadialTest) (p : Sphere) (i : Fin 3) :
    nablaS (sliceCore R hR f) p i = R • nablaRadialTangent f.val (R • p.val) i := by
  rw [nablaS_with_any_extension (sliceCore R hR f)
    (f.property.1.comp (contDiff_const.smul contDiff_id)) (fun _ => rfl)]
  have hd := ((f.property.1.differentiable (by simp) (R • p.val)).hasFDerivAt.comp p.val
    ((hasFDerivAt_id p.val).const_smul R)).fderiv
  change fderiv ℝ (fun x => f.val (R • x)) p.val = _ at hd
  change (fderiv ℝ (fun x => f.val (R • x)) p.val) _ + _ = _
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, sliceCore_apply]
  rw [nablaRadialTangent, tangent_scaled_sphere R hR p i, smul_add,
    ← diagonalAd_smul_left, connection_scaled R hR p i, connection_tangent p i]

theorem slice_Uinv (R : ℝ) (hR : 0 < R) (f : RadialTest) :
    sliceCore R hR (UinvTest f) = UinvCore (sliceCore R hR f) := by
  apply Subtype.ext
  funext p
  change Uinv2 f.val (R • p.val) = frame (-1) p.val (f.val (R • p.val))
  rw [Uinv2, norm_scaled_sphere R hR p, frame_smul_base, smul_smul,
    inv_mul_cancel₀ hR.ne', one_smul]

/-- Pointwise slice identity needed only to extend the pairing on compact tests.
No completion, H_S domain bridge or spectral assertion is made. -/
theorem slice_Omega (R : ℝ) (hR : 0 < R) (f : RadialTest) (p : Sphere) (hp : p ∈ upper) :
    (OmegaTest f).val (R • p.val) = Omega (sliceCore R hR f) p := by
  have hs := slice_Uinv R hR f
  have hn (i : Fin 3) := slice_nabla R hR (UinvTest f) p i
  rw [hs] at hn
  have hh (i : Fin 3) :
      higgsAction (UinvCore (sliceCore R hR f)) p i =
        R • diagonalAd (modelHiggs (R • p.val) i) (Uinv2 f.val (R • p.val)) := by
    rw [higgsAction_source _ ⟨p, hp⟩ i]
    rw [← hs]
    change diagonalAd (modelHiggs p.val i) (Uinv2 f.val (R • p.val)) = _
    rw [← diagonalAd_smul_left, higgs_scaled R hR p hp i]
  change angularAtRadius (Uinv2 f.val) (R • p.val) = _
  simp only [Omega, angularOriginal, hn, hh, angularAtRadius, norm_scaled_sphere R hR p,
    smul_add, map_smul, UinvTest]

theorem sourcePairing_Omega_left (R : ℝ) (hR : 0 < R) (f g : RadialTest) :
    (∫ p : Sphere, ⟪(OmegaTest f).val (R • p.val), g.val (R • p.val)⟫_ℝ ∂area) =
      ∫ p : Sphere, ⟪Omega (sliceCore R hR f) p, (sliceCore R hR g).val p⟫_ℝ ∂area := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem upper_open.measurableSet] with p hp
  rw [sliceCore_apply, slice_Omega R hR f p hp]

theorem sourcePairing_Omega_right (R : ℝ) (hR : 0 < R) (f g : RadialTest) :
    (∫ p : Sphere, ⟪f.val (R • p.val), (OmegaTest g).val (R • p.val)⟫_ℝ ∂area) =
      ∫ p : Sphere, ⟪(sliceCore R hR f).val p, Omega (sliceCore R hR g) p⟫_ℝ ∂area := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem upper_open.measurableSet] with p hp
  rw [sliceCore_apply, slice_Omega R hR g p hp]

/-- Conditional extension of the existing Written core row; its truth is not
postulated as an axiom. No new analytic premise or original-data assertion. -/
theorem source_symmetry_of_core (h : ISymmetryCore) : ISymmetrySource := by
  apply ISymmetrySource_pairing_iff.mpr
  intro f g
  rw [sourcePairing_radial, sourcePairing_radial]
  apply integral_congr_ae
  have hRae : ∀ᵐ R : ℝ ∂radialMeasure, 0 < R := ae_restrict_mem measurableSet_Ioi
  filter_upwards [hRae] with R hR
  rw [sourcePairing_Omega_left R hR f g, sourcePairing_Omega_right R hR f g,
    ISymmetryCore_integral_iff.mp h (sliceCore R hR f) (sliceCore R hR g)]

end KWKerRealISymmetryExt721

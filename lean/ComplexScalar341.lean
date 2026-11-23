import RealProjection341

set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate
namespace KWComplexIBP341
open MeasureTheory KWSeamm280 KWA3StaticSlices KWPairIBP336 KWCoordinates338 KWHx612

/-- Whole-space volume IBP, with conjugation in the first factor. -/
theorem complex_scalar_ibp (f g : X3 → ℂ) (j : Fin 3)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcf : HasCompactSupport f) (hcg : HasCompactSupport g) :
    (∫ x, conj (cderiv j f x) * g x) =
      -(∫ x, conj (f x) * cderiv j g x) := by
  have hfr : ContDiff ℝ ∞ (fun q => (f q).re) := Complex.reCLM.contDiff.comp hf
  have hfi : ContDiff ℝ ∞ (fun q => (f q).im) := Complex.imCLM.contDiff.comp hf
  have hgr : ContDiff ℝ ∞ (fun q => (g q).re) := Complex.reCLM.contDiff.comp hg
  have hgi : ContDiff ℝ ∞ (fun q => (g q).im) := Complex.imCLM.contDiff.comp hg
  have hcfr : HasCompactSupport (fun q => (f q).re) :=
    hcf.comp_left (g := Complex.re) (by simp)
  have hcfi : HasCompactSupport (fun q => (f q).im) :=
    hcf.comp_left (g := Complex.im) (by simp)
  have hcgr : HasCompactSupport (fun q => (g q).re) :=
    hcg.comp_left (g := Complex.re) (by simp)
  have hcgi : HasCompactSupport (fun q => (g q).im) :=
    hcg.comp_left (g := Complex.im) (by simp)
  have irr := scalar_products_integrable _ _ j hfr hgr hcfr
  have iii := scalar_products_integrable _ _ j hfi hgi hcfi
  have iri := scalar_products_integrable _ _ j hfr hgi hcfr
  have iir := scalar_products_integrable _ _ j hfi hgr hcfi
  have hrr : (∫ x, spatialCoordDeriv (fun q => (f q).re) x j * (g x).re) =
      -(∫ x, (f x).re * spatialCoordDeriv (fun q => (g q).re) x j) :=
    real_projection_ibp f g j hf hg hcf hcg
  have hii : (∫ x, spatialCoordDeriv (fun q => (f q).im) x j * (g x).im) =
      -(∫ x, (f x).im * spatialCoordDeriv (fun q => (g q).im) x j) :=
    scalar_spatial_ibp _ _ j hfi hgi hcfi hcgi
  have hri : (∫ x, spatialCoordDeriv (fun q => (f q).re) x j * (g x).im) =
      -(∫ x, (f x).re * spatialCoordDeriv (fun q => (g q).im) x j) :=
    scalar_spatial_ibp _ _ j hfr hgi hcfr hcgi
  have hir : (∫ x, spatialCoordDeriv (fun q => (f q).im) x j * (g x).re) =
      -(∫ x, (f x).im * spatialCoordDeriv (fun q => (g q).re) x j) :=
    scalar_spatial_ibp _ _ j hfi hgr hcfi hcgr
  have hi := complex_scalar_integrable f g j hf hg hcf
  have hrL : (∫ x, conj (cderiv j f x) * g x).re =
      ∫ x, (conj (cderiv j f x) * g x).re :=
    (Complex.reCLM.integral_comp_comm hi.1).symm
  have hrR : (∫ x, conj (f x) * cderiv j g x).re =
      ∫ x, (conj (f x) * cderiv j g x).re :=
    (Complex.reCLM.integral_comp_comm hi.2.1).symm
  have hmL : (∫ x, conj (cderiv j f x) * g x).im =
      ∫ x, (conj (cderiv j f x) * g x).im :=
    (Complex.imCLM.integral_comp_comm hi.1).symm
  have hmR : (∫ x, conj (f x) * cderiv j g x).im =
      ∫ x, (conj (f x) * cderiv j g x).im :=
    (Complex.imCLM.integral_comp_comm hi.2.1).symm
  apply Complex.ext
  · rw [hrL, Complex.neg_re, hrR]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, cderiv_re,
      cderiv_im, neg_mul, sub_neg_eq_add]
    rw [integral_add irr.1 iii.1, integral_add irr.2.1 iii.2.1, hrr, hii]
    ring
  · rw [hmL, Complex.neg_im, hmR]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, cderiv_re,
      cderiv_im, neg_mul, ← sub_eq_add_neg]
    rw [integral_sub iri.1 iir.1, integral_sub iri.2.1 iir.2.1, hri, hir]
    ring

/-- Actual coordinate specialization consumed by the finite pairing assembly. -/
theorem actual_complex_coord_ibp (v w : testSpace) (j : Fin 3)
    (a b : Fin 8 × Fin 3) :
    (∫ x, conj (cderiv j (fun q => v.val q a) x) * w.val x b) =
      -(∫ x, conj (v.val x a) * cderiv j (fun q => w.val q b) x) := by
  exact complex_scalar_ibp _ _ j
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) a).contDiff.comp v.property.1)
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) b).contDiff.comp w.property.1)
    (v.property.2.1.comp_left (g := fun z : KWSzaHtail258.CValue => z a) (by simp))
    (w.property.2.1.comp_left (g := fun z : KWSzaHtail258.CValue => z b) (by simp))

end KWComplexIBP341

import Input1WeakAngular042
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped ContDiff InnerProductSpace RealInnerProductSpace
namespace Input1Localization043

noncomputable def localize (F : Space → ℝ) (hF : ContDiff ℝ ∞ F) (xi : Core) : Core :=
  ⟨fun p => F p.val • xi.val p, by
    refine ⟨⟨fun q => F q • ambientExtension xi q,
      hF.smul (ambientExtension_smooth xi), ?_⟩,
      HasCompactSupport.of_compactSpace _, ?_⟩
    · intro p; simp only [ambientExtension_restrict]
    · apply Set.Subset.trans (closure_minimal ?_ (isClosed_tsupport xi.val)) xi.property.2.2
      intro p hp
      apply subset_closure
      intro hz
      exact hp (by simp only [hz, smul_zero])⟩

theorem ad_smul (a : Space) (c : ℝ) (v : V) :
    diagonalAd a (c • v) = c • diagonalAd a v := by
  ext ⟨r,j⟩
  fin_cases j <;> simp [diagonalAd, taubesBracket] <;> ring

theorem frame_smul (e : ℝ) (q : Space) (c : ℝ) (v : V) :
    frame e q (c • v) = c • frame e q v := by
  simp only [frame, map_smul, smul_add, smul_smul]
  module

theorem scalar_nabla (F : Space → ℝ) (hF : ContDiff ℝ ∞ F)
    (xi eta : Core) (he : ∀ p : Sphere, eta.val p = F p.val • xi.val p)
    (p : Sphere) (j : Fin 3) :
    nablaS eta p j = F p.val • nablaS xi p j +
      fderiv ℝ F p.val (tangentProjection p (sigma j)) • xi.val p := by
  rw [nablaS_with_any_extension eta (hF.smul (ambientExtension_smooth xi))
    (fun p => by rw [ambientExtension_restrict, he])]
  have hd := ((hF.differentiable (by simp) p.val).hasFDerivAt).smul
    (((ambientExtension_smooth xi).differentiable (by simp) p.val).hasFDerivAt)
  rw [hd.fderiv]
  change F p.val • fderiv ℝ (ambientExtension xi) p.val (tangentProjection p (sigma j)) +
    fderiv ℝ F p.val (tangentProjection p (sigma j)) • ambientExtension xi p.val +
    diagonalAd (connection p (tangentProjection p (sigma j))) (eta.val p) = _
  rw [ambientExtension_restrict, he, ad_smul]
  simp only [nablaS, smul_add]
  module

theorem scalar_higgs (F : Space → ℝ) (xi eta : Core)
    (he : ∀ p : Sphere, eta.val p = F p.val • xi.val p)
    (p : Sphere) (j : Fin 3) :
    higgsAction eta p j = F p.val • higgsAction xi p j := by
  simp only [higgsAction, he, smul_comm (tau p)⁻¹ (F p.val), ad_smul]

theorem scalar_localization (F : Space → ℝ) (hF : ContDiff ℝ ∞ F) (xi : Core) :
    ∃ eta : Core,
      (∀ p : Sphere, eta.val p = F p.val • xi.val p) ∧
      (∀ p : Sphere, Omega eta p = F p.val • Omega xi p +
        ∑ j : Fin 3, (fderiv ℝ F p.val (tangentProjection p (sigma j))) •
          frame 1 (sigma j) (Uinv p (xi.val p))) := by
  refine ⟨localize F hF xi, fun _ => rfl, ?_⟩
  have he (p : Sphere) : (UinvCore (localize F hF xi)).val p =
      F p.val • (UinvCore xi).val p := frame_smul (-1) p.val _ _
  intro p
  simp only [Omega, angularOriginal, scalar_nabla F hF _ _ he,
    scalar_higgs F _ _ he, map_add, map_smul]
  simp only [Fin.sum_univ_three, frame, sigma, EuclideanSpace.single_apply]
  change _ = _ + (_ • (0 • _ + (1 * 1) • gamma1 _ + (1 * 0) • gamma2 _) +
    _ • (0 • _ + (1 * 0) • gamma1 _ + (1 * 1) • gamma2 _) +
    _ • (1 • _ + (1 * 0) • gamma1 _ + (1 * 0) • gamma2 _))
  simp only [mul_one, mul_zero, zero_smul, one_smul, zero_add, add_zero, smul_add]
  rw [show (UinvCore xi).val p = Uinv p (xi.val p) from rfl]
  module
end Input1Localization043

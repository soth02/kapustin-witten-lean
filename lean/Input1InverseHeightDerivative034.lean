import Input1InverseHeightCore034
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace
namespace Input1InverseHeightDerivative034

theorem ad_smul (a : Space) (r : ℝ) (v : V) :
    diagonalAd a (r • v) = r • diagonalAd a v := by
  ext k
  rcases k with ⟨k, i⟩
  fin_cases i <;> simp [diagonalAd, taubesBracket] <;> ring

theorem height_tangent (p : Sphere) (j : Fin 3) :
    tangentProjection p (sigma j) 2 =
      (if j = (2 : Fin 3) then (1 : ℝ) else 0) - p.val j * tau p := by
  simp [tangentProjection, sigma, EuclideanSpace.inner_single_right, tau,
    EuclideanSpace.single_apply, eq_comm]

theorem core_zero_at_height_zero (xi : Core) (p : Sphere) (hp : tau p = 0) :
    xi.val p = 0 := by
  by_contra h
  have hs := xi.property.2.2 (subset_tsupport xi.val h)
  change 0 < tau p at hs
  rw [hp] at hs
  exact (lt_irrefl 0) hs

/-- Local zero sphere traces have zero tangent derivative; no normal claim. -/
theorem tangent_zero_off_support (xi : Core) (p : Sphere)
    (hp : p ∉ tsupport xi.val) (v : Space) :
    fderiv ℝ (ambientExtension xi) p.val (tangentProjection p v) = 0 := by
  let w := tangentProjection p v
  have hd := sphereCurve_deriv p w (tangentProjection_orthogonal p v)
  have hc := hd.continuousAt
  obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp (isClosed_tsupport xi.val).isOpen_compl
  have hpU : p.val ∈ U := by
    have : p ∈ ((tsupport xi.val)ᶜ : Set Sphere) := hp
    rw [← heq] at this
    exact this
  have hevU : ∀ᶠ t in 𝓝 (0 : ℝ), sphereCurve p.val w t ∈ U := by
    apply hc.eventually (hU.mem_nhds _)
    simpa only [sphereCurve_zero] using hpU
  have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), p.val + t • w ≠ 0 := by
    apply (line_deriv p.val w).continuousAt.eventually_ne
    simp only [zero_smul, add_zero]
    exact norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hev : (fun t => ambientExtension xi (sphereCurve p.val w t)) =ᶠ[𝓝 0]
      (fun _ => (0 : V)) := by
    filter_upwards [hevU, hne] with t ht hnt
    let q : Sphere := ⟨sphereCurve p.val w t,
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hnt)⟩
    have hq : q ∉ tsupport xi.val := by
      change q ∈ ((tsupport xi.val)ᶜ : Set Sphere)
      rw [← heq]
      exact ht
    rw [show sphereCurve p.val w t = q.val from rfl, ambientExtension_restrict]
    by_contra h
    exact hq (subset_tsupport xi.val h)
  have hdF := ((ambientExtension_smooth xi).differentiable (by simp)
    (sphereCurve p.val w 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [sphereCurve_zero] at hdF
  exact hdF.unique ((hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq hev)

theorem nabla_zero_at_height_zero (xi : Core) (p : Sphere) (hp : tau p = 0)
    (j : Fin 3) : nablaS xi p j = 0 := by
  have hout : p ∉ tsupport xi.val := by
    intro hs
    have h := xi.property.2.2 hs
    change 0 < tau p at h
    rw [hp] at h
    exact (lt_irrefl 0) h
  simp only [nablaS, tangent_zero_off_support xi p hout,
    core_zero_at_height_zero xi p hp, zero_add]
  have h := ad_smul (connection p (tangentProjection p (sigma j))) 0 (0 : V)
  simpa only [zero_smul] using h

theorem height_product_derivative (xi eta : Core)
    (htrace : ∀ p : Sphere, xi.val p = tau p • eta.val p)
    (p : Sphere) (j : Fin 3) :
    nablaS xi p j = tau p • nablaS eta p j +
      ((if j = (2 : Fin 3) then (1 : ℝ) else 0) - p.val j * tau p) • eta.val p := by
  let H : Space → V := fun q => (q 2) • ambientExtension eta q
  have hcoord : ContDiff ℝ ∞ (fun q : Space => q 2) :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)).contDiff
  have hH : ContDiff ℝ ∞ H := hcoord.smul (ambientExtension_smooth eta)
  rw [nablaS_with_any_extension xi hH (fun q => by
    dsimp [H]; rw [ambientExtension_restrict]; exact (htrace q).symm)]
  have hd := ((show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt).smul
    ((ambientExtension_smooth eta).differentiable (by simp) p.val).hasFDerivAt
  rw [show fderiv ℝ H p.val = _ from hd.fderiv]
  change p.val 2 • fderiv ℝ (ambientExtension eta) p.val (tangentProjection p (sigma j)) +
    tangentProjection p (sigma j) 2 • ambientExtension eta p.val +
    diagonalAd (connection p (tangentProjection p (sigma j))) (xi.val p) = _
  rw [ambientExtension_restrict, height_tangent, htrace p, ad_smul]
  simp only [nablaS, smul_add]
  change tau p • _ + _ + _ = _
  abel

theorem inverse_height_core_derivative (xi : Core) :
    ∃ eta : Core,
      (∀ p : Sphere, eta.val p = (tau p)⁻¹ • xi.val p) ∧
      (∀ (p : Sphere) (j : Fin 3),
        nablaS eta p j = (tau p)⁻¹ • nablaS xi p j -
          (((tau p)⁻¹)^2 *
            ((if j = (2 : Fin 3) then (1 : ℝ) else 0) - p.val j * tau p)) • xi.val p) := by
  obtain ⟨eta, heta⟩ := Input1InverseHeightCore034.inverse_height_core xi
  refine ⟨eta, heta, ?_⟩
  have htrace : ∀ p : Sphere, xi.val p = tau p • eta.val p := by
    intro p
    rw [heta p]
    by_cases hp : tau p = 0
    · rw [core_zero_at_height_zero xi p hp]; simp
    · rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
  intro p j
  by_cases hp : tau p = 0
  · rw [nabla_zero_at_height_zero eta p hp j, hp]; simp
  · have h := height_product_derivative xi eta htrace p j
    have hscaled := congrArg (fun v : V => (tau p)⁻¹ • v) h
    dsimp only at hscaled
    rw [smul_add, smul_smul, inv_mul_cancel₀ hp, one_smul, heta p,
      smul_smul, smul_smul] at hscaled
    rw [pow_two]
    have he : ((tau p)⁻¹ *
        ((if j = (2 : Fin 3) then (1 : ℝ) else 0) - p.val j * tau p)) * (tau p)⁻¹ =
        ((tau p)⁻¹ * (tau p)⁻¹) *
        ((if j = (2 : Fin 3) then (1 : ℝ) else 0) - p.val j * tau p) := by ring
    rw [he] at hscaled
    exact (eq_sub_iff_add_eq).mpr hscaled.symm
end Input1InverseHeightDerivative034

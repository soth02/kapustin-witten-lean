import CoreAnalysis717
import Mathlib.Tactic.FunProp

set_option autoImplicit false
noncomputable section
namespace KWKerRealSourceBindCore717
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace

theorem tangentProjection_orthogonal (p : Sphere) (v : Space) :
    ⟪p.val, tangentProjection p v⟫_ℝ = 0 := by
  have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  unfold tangentProjection
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

/-- A normalized straight line gives a curve on the sphere with any prescribed
tangent velocity. This proof is independent of the choice of ambient extension. -/
noncomputable def sphereCurve (p v : Space) (h : ℝ) : Space :=
  ‖p + h • v‖⁻¹ • (p + h • v)
theorem sphereCurve_zero (p : Sphere) (v : Space) : sphereCurve p.val v 0 = p.val := by
  have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  simp [sphereCurve, hn]
theorem line_deriv (p v : Space) : HasDerivAt (fun h : ℝ => p + h • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
theorem sphereCurve_deriv (p : Sphere) (v : Space) (hv : ⟪p.val, v⟫_ℝ = 0) :
    HasDerivAt (sphereCurve p.val v) v 0 := by
  have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hl := line_deriv p.val v
  have h0 : p.val + (0 : ℝ) • v ≠ 0 := by
    rw [zero_smul, add_zero]
    exact norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hs := hl.norm_sq
  have hs0 : ‖p.val + (0 : ℝ) • v‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have hnorm : HasDerivAt (fun h : ℝ => ‖p.val + h • v‖)
      (2 * ⟪p.val + (0 : ℝ) • v, v⟫_ℝ /
        (2 * Real.sqrt (‖p.val + (0 : ℝ) • v‖^2))) 0 :=
    (hs.sqrt hs0).congr_of_eventuallyEq
      (Eventually.of_forall (fun h => (Real.sqrt_sq (norm_nonneg _)).symm))
  have hinv := hnorm.inv (norm_ne_zero_iff.mpr h0)
  refine (hinv.smul hl).congr_deriv ?_
  simp [hn, hv]

/-- Literal tangent derivatives agree for any two smooth ambient extensions of
the same sphere section. Normal derivatives are not identified. -/
theorem tangent_derivative_independent {F G : Space → V}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (heq : ∀ p : Sphere, F p.val = G p.val) (p : Sphere) (v : Space) :
    fderiv ℝ F p.val (tangentProjection p v) =
      fderiv ℝ G p.val (tangentProjection p v) := by
  let w := tangentProjection p v
  have hw : ⟪p.val, w⟫_ℝ = 0 := tangentProjection_orthogonal p v
  have hg := sphereCurve_deriv p w hw
  have hdF := ((hF.differentiable (by simp) (sphereCurve p.val w 0)).hasFDerivAt
    ).comp_hasDerivAt 0 hg
  have hdG := ((hG.differentiable (by simp) (sphereCurve p.val w 0)).hasFDerivAt
    ).comp_hasDerivAt 0 hg
  rw [sphereCurve_zero] at hdF hdG
  have hev : (fun h => F (sphereCurve p.val w h)) =ᶠ[𝓝 0]
      (fun h => G (sphereCurve p.val w h)) := by
    have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    have hp0 : p.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    have hne : ∀ᶠ h in 𝓝 (0 : ℝ), p.val + h • w ≠ 0 := by
      apply (line_deriv p.val w).continuousAt.eventually_ne
      simpa using hp0
    filter_upwards [hne] with h hh
    have hm : sphereCurve p.val w h ∈ sphere (0 : Space) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hh)
    exact heq ⟨_, hm⟩
  exact hdF.unique (hdG.congr_of_eventuallyEq hev)

theorem nablaS_with_any_extension (xi : Core) {F : Space → V}
    (hF : ContDiff ℝ ∞ F) (htrace : ∀ p : Sphere, F p.val = xi.val p)
    (p : Sphere) (i : Fin 3) :
    nablaS xi p i = fderiv ℝ F p.val (tangentProjection p (sigma i)) +
      diagonalAd (connection p (tangentProjection p (sigma i))) (xi.val p) := by
  dsimp only [nablaS]
  rw [tangent_derivative_independent (ambientExtension_smooth xi) hF
    (fun p => (ambientExtension_restrict xi p).trans (htrace p).symm) p (sigma i)]

theorem continuous_V_of_coordinates {X : Type*} [TopologicalSpace X] {f : X → V}
    (h : ∀ k, Continuous (fun x => f x k)) : Continuous f := by
  exact (EuclideanSpace.equiv (Fin 8 × Fin 3) ℝ).symm.continuous.comp (continuous_pi h)
theorem continuous_Space_of_coordinates {X : Type*} [TopologicalSpace X] {f : X → Space}
    (h : ∀ k, Continuous (fun x => f x k)) : Continuous f := by
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi h)
theorem continuous_coordinate (i : Fin 3) : Continuous (fun p : Sphere => p.val i) :=
  (show Space →L[ℝ] ℝ from EuclideanSpace.proj i).continuous.comp continuous_subtype_val
theorem tangentProjection_continuous (v : Space) : Continuous (fun p : Sphere => tangentProjection p v) := by
  unfold tangentProjection
  have hp : Continuous (fun p : Sphere => p.val) := continuous_subtype_val
  have hi : Continuous (fun p : Sphere => ⟪p.val, v⟫_ℝ) :=
    hp.inner (𝕜 := ℝ) continuous_const
  exact continuous_const.sub (hi.smul hp)
theorem connection_continuous (v : Sphere → Space) (hv : Continuous v) :
    Continuous (fun p : Sphere => connection p (v p)) := by
  have hv0 : Continuous (fun p => v p 0) :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj 0).continuous.comp hv
  have hv1 : Continuous (fun p => v p 1) :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj 1).continuous.comp hv
  unfold connection
  apply Continuous.smul _ continuous_const
  exact (((continuous_coordinate 0).mul hv1).sub ((continuous_coordinate 1).mul hv0)).div
    (continuous_const.add ((continuous_tau.pow 2).div_const 3)) (fun p => ne_of_gt (Q2_pos p))

theorem diagonalAd_continuous (a : Sphere → Space) (v : Sphere → V)
    (ha : Continuous a) (hv : Continuous v) : Continuous (fun p => diagonalAd (a p) (v p)) := by
  apply continuous_V_of_coordinates
  intro k
  have hac (i : Fin 3) : Continuous (fun p => a p i) :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj i).continuous.comp ha
  have hvc (i : Fin 3) : Continuous (fun p => v p (k.1, i)) :=
    (show V →L[ℝ] ℝ from EuclideanSpace.proj (k.1, i)).continuous.comp hv
  rcases k with ⟨k, i⟩
  fin_cases i <;> dsimp [diagonalAd, taubesBracket] <;> fun_prop

theorem nablaS_continuous (xi : Core) (i : Fin 3) : Continuous (fun p => nablaS xi p i) := by
  unfold nablaS
  apply Continuous.add
  · exact ((ambientExtension_smooth xi).continuous_fderiv_apply (by simp)).comp
      (continuous_subtype_val.prodMk (tangentProjection_continuous (sigma i)))
  · exact diagonalAd_continuous _ _
      (connection_continuous _ (tangentProjection_continuous (sigma i))) (core_continuous xi)
theorem energy2_integrable (xi : Core) :
    Integrable (fun p : Sphere => ∑ i : Fin 3, ‖nablaS xi p i‖^2) area := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact continuous_finset_sum _ (fun i _ => (nablaS_continuous xi i).norm.pow 2)

end KWKerRealSourceBindCore717

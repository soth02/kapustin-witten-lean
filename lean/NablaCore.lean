import CoreDifferential717
import Mathlib.Analysis.Calculus.ContDiff.WithLp
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 Set Filter Metric
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace
namespace Input1NablaCore068

def ambientTangent (j : Fin 3) (q : Space) : Space :=
  sigma j - ⟪q, sigma j⟫_ℝ • q

def ambientConnection (j : Fin 3) (q : Space) : Space :=
  ((q 0 * ambientTangent j q 1 - q 1 * ambientTangent j q 0) /
    (1 + (q 2)^2 / 3)) • sigma 2

theorem tangent_smooth (j : Fin 3) : ContDiff ℝ ∞ (ambientTangent j) := by
  exact contDiff_const.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id)

theorem connection_smooth (j : Fin 3) : ContDiff ℝ ∞ (ambientConnection j) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun q : Space => q i) :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff
  have hw (i : Fin 3) : ContDiff ℝ ∞ (fun q : Space => ambientTangent j q i) :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.comp (tangent_smooth j)
  exact ((((hc 0).mul (hw 1)).sub ((hc 1).mul (hw 0))).div
    (contDiff_const.add ((hc 2).pow 2 |>.div_const 3))
    (fun q => ne_of_gt (by positivity : (0 : ℝ) < 1 + (q 2)^2 / 3))).smul contDiff_const

theorem ad_smooth {a : Space → Space} {v : Space → V}
    (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun q => diagonalAd (a q) (v q)) := by
  apply (contDiff_piLp 2).mpr
  intro k
  have hac (i : Fin 3) : ContDiff ℝ ∞ (fun q => a q i) :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.comp ha
  have hvc (i : Fin 3) : ContDiff ℝ ∞ (fun q => v q (k.1, i)) :=
    (show V →L[ℝ] ℝ from EuclideanSpace.proj (k.1, i)).contDiff.comp hv
  rcases k with ⟨k, i⟩
  fin_cases i <;> dsimp [diagonalAd, taubesBracket]
  · exact contDiff_const.mul (((hac 1).mul (hvc 2)).sub ((hac 2).mul (hvc 1)))
  · exact contDiff_const.mul (((hac 2).mul (hvc 0)).sub ((hac 0).mul (hvc 2)))
  · exact contDiff_const.mul (((hac 0).mul (hvc 1)).sub ((hac 1).mul (hvc 0)))

def derivativeExtension (xi : Core) (j : Fin 3) (q : Space) : V :=
  fderiv ℝ (ambientExtension xi) q (ambientTangent j q) +
    diagonalAd (ambientConnection j q) (ambientExtension xi q)

theorem derivativeExtension_smooth (xi : Core) (j : Fin 3) :
    ContDiff ℝ ∞ (derivativeExtension xi j) := by
  exact ((ambientExtension_smooth xi).fderiv_right (by simp)).clm_apply
    (tangent_smooth j) |>.add (ad_smooth (connection_smooth j) (ambientExtension_smooth xi))

theorem derivativeExtension_trace (xi : Core) (j : Fin 3) (p : Sphere) :
    derivativeExtension xi j p.val = nablaS xi p j := by
  simp only [derivativeExtension, ambientTangent, ambientConnection, nablaS,
    tangentProjection, connection, Q2, tau, ambientExtension_restrict]

theorem nablaS_smooth (xi : Core) (j : Fin 3) :
    SmoothSection (fun p => nablaS xi p j) :=
  ⟨derivativeExtension xi j, derivativeExtension_smooth xi j,
    derivativeExtension_trace xi j⟩

theorem nablaS_zero_off_support (xi : Core) (j : Fin 3) (p : Sphere)
    (hp : p ∉ tsupport xi.val) : nablaS xi p j = 0 := by
  have hz : xi.val =ᶠ[𝓝 p] (fun _ => 0) :=
    not_mem_tsupport_iff_eventuallyEq.mp hp
  obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ p _).mp hz
  let w := tangentProjection p (sigma j)
  have hg := sphereCurve_deriv p w (tangentProjection_orthogonal p (sigma j))
  have hd := ((ambientExtension_smooth xi).differentiable (by simp)
    (sphereCurve p.val w 0)).hasFDerivAt.comp_hasDerivAt 0 hg
  rw [sphereCurve_zero] at hd
  have hev : (fun h => ambientExtension xi (sphereCurve p.val w h)) =ᶠ[𝓝 0]
      (fun _ => (0 : V)) := by
    have hinu : ∀ᶠ h in 𝓝 (0 : ℝ), sphereCurve p.val w h ∈ u := by
      apply hg.continuousAt.tendsto.eventually
      simpa only [sphereCurve_zero] using hu
    have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    have hp0 : p.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    have hne : ∀ᶠ h in 𝓝 (0 : ℝ), p.val + h • w ≠ 0 := by
      apply (line_deriv p.val w).continuousAt.eventually_ne
      simpa using hp0
    filter_upwards [hinu, hne] with h hh hhne
    have hm : sphereCurve p.val w h ∈ sphere (0 : Space) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hhne)
    rw [ambientExtension_restrict xi ⟨_, hm⟩]
    exact hus hh
  have hd0 := hd.unique ((hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq hev)
  have hz0 : xi.val p = 0 := hz.eq_of_nhds
  change fderiv ℝ (ambientExtension xi) p.val w +
    diagonalAd (connection p w) (xi.val p) = 0
  rw [hd0, hz0, zero_add]
  ext k
  rcases k with ⟨k, i⟩
  fin_cases i <;> simp [diagonalAd, taubesBracket]

theorem nablaS_support (xi : Core) (j : Fin 3) :
    tsupport (fun p => nablaS xi p j) ⊆ tsupport xi.val := by
  apply closure_minimal
  · intro p hp
    by_contra hn
    exact hp (nablaS_zero_off_support xi j p hn)
  · exact isClosed_closure

theorem nablaS_core (xi : Core) (j : Fin 3) :
    ∃ eta : Core, ∀ p : Sphere, eta.val p = nablaS xi p j := by
  refine ⟨⟨fun p => nablaS xi p j, nablaS_smooth xi j,
    HasCompactSupport.of_compactSpace _, (nablaS_support xi j).trans xi.property.2.2⟩,
    fun _ => rfl⟩

end Input1NablaCore068

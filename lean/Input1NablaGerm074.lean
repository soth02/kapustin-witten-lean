import Input1AngularTrace061
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open Set Filter Metric
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace
namespace Input1NablaGerm074

theorem nablaS_germ (xi : Core) (H : Space → V) (q : Sphere) (j : Fin 3)
    (hH : DifferentiableAt ℝ H q.val)
    (hloc : ∀ᶠ q' in nhds q, xi.val q' = H q'.val) :
    nablaS xi q j = nablaCartesian H q.val j - q.val j • fderiv ℝ H q.val q.val := by
  let w := tangentProjection q (sigma j)
  have curve := sphereCurve_deriv q w (tangentProjection_orthogonal q (sigma j))
  have dh := (show DifferentiableAt ℝ H (sphereCurve q.val w 0) by
    simpa only [sphereCurve_zero] using hH).hasFDerivAt.comp_hasDerivAt 0 curve
  have de := ((ambientExtension_smooth xi).differentiable (by simp)
    (sphereCurve q.val w 0)).hasFDerivAt.comp_hasDerivAt 0 curve
  rw [sphereCurve_zero] at dh de
  obtain ⟨U, hU, hspec⟩ := (mem_nhds_subtype _ q _).mp hloc
  have he : (fun t => ambientExtension xi (sphereCurve q.val w t)) =ᶠ[𝓝 0]
      (fun t => H (sphereCurve q.val w t)) := by
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), sphereCurve q.val w t ∈ U :=
      curve.continuousAt.tendsto.eventually (by simpa only [sphereCurve_zero] using hU)
    have hq0 : q.val ≠ 0 := norm_ne_zero_iff.mp (by rw [Input1AngularTrace061.unit_norm q]; exact one_ne_zero)
    have hn : ∀ᶠ t in 𝓝 (0 : ℝ), q.val + t • w ≠ 0 := by
      apply (line_deriv q.val w).continuousAt.eventually_ne
      simpa using hq0
    filter_upwards [hnear, hn] with t ht hne
    have hm : sphereCurve q.val w t ∈ sphere (0 : Space) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hne)
    rw [ambientExtension_restrict xi ⟨_, hm⟩]
    exact hspec ht
  have hd := de.unique (dh.congr_of_eventuallyEq he)
  change fderiv ℝ (ambientExtension xi) q.val w +
    diagonalAd (connection q (tangentProjection q (sigma j))) (xi.val q) = _
  rw [hd, Input1AngularTrace061.connection_projected, hloc.self_of_nhds]
  have hi : ⟪q.val, sigma j⟫_ℝ = q.val j := by simp [sigma, EuclideanSpace.inner_single_right]
  simp only [w, tangentProjection, hi, map_sub, map_smul, nablaCartesian]
  abel

end Input1NablaGerm074
#print axioms Input1NablaGerm074.nablaS_germ

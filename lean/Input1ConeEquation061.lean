import Input1ConeIdentity061
import Input1ClassicalGerm060
import Input1DiskCoreLocal059
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1UpperGraphGeometry1547
open scoped ContDiff
namespace Input1ConeEquation061

theorem normalized_norm (q : Space) (hq : q ≠ 0) : ‖‖q‖⁻¹ • q‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg q)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

theorem normalized_upper (q : Space) (hq : 0 < q 2) :
    0 < (‖q‖⁻¹ • q) 2 := by
  have hn : q ≠ 0 := by intro h; simpa [h] using hq
  change 0 < ‖q‖⁻¹ * q 2
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) hq

theorem Xi2_germ {f g : Space → V} {q : Space} (h : f =ᶠ[nhds q] g) :
    Xi2 f q = Xi2 g q := by
  have hd := h.fderiv_eq (𝕜 := ℝ)
  have hv := h.eq_of_nhds
  simp only [Xi2, nablaCartesian, hd, hv]

theorem cone_equation (f0 : Sphere → V) (lambda : ℝ)
    (hweak : Input1IntegralWeak1540.WeakOmega f0 lambda)
    (H : E → V) (hH : ContDiffOn ℝ ∞ H B)
    (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (q : Space) (hq : 0 < q 2) :
    Xi2 (fun x : Space => ‖x‖ ^ (-lambda) • frame (-1) (‖x‖⁻¹ • x)
        (H ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(‖x‖⁻¹ • x) 0, (‖x‖⁻¹ • x) 1]))) q = 0 := by
  have hq0 : q ≠ 0 := by intro h; simpa [h] using hq
  let p : Sphere := ⟨‖q‖⁻¹ • q, by
    simpa only [Metric.mem_sphere, dist_zero_right] using normalized_norm q hq0⟩
  have hp : p ∈ upper := normalized_upper q hq
  have hb : ‖diskCoordinates p‖ < 1 := diskCoordinates_mem_B p hp
  let r : ℝ := (‖diskCoordinates p‖ + 1) / 2
  have hpr : ‖diskCoordinates p‖ < r := by dsimp [r]; linarith
  have hr : r < 1 := by dsimp [r]; linarith
  obtain ⟨xi, hxi⟩ := Input1DiskCoreLocal059.core_of_disk_smooth H hH r hr
  have hloc : xi.val =ᶠ[nhds p] (fun s => H (diskCoordinates s)) := by
    filter_upwards [upper_open.mem_nhds hp,
      (isOpen_lt continuous_diskCoordinates.norm continuous_const).mem_nhds hpr] with s hs hs'
    exact hxi s hs hs'
  have heigen := Input1ClassicalGerm060.classical_eigen_germ f0 lambda hweak H hae xi p hp hloc
  have hnorm : ContinuousAt (fun x : Space => ‖x‖⁻¹ • x) q :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hq0)).smul continuousAt_id
  have hplan : ContinuousAt (fun x : Space =>
      Input1DiskCoreLocal059.planar (‖x‖⁻¹ • x)) q :=
    Input1DiskCoreLocal059.planar_contDiff.continuous.continuousAt.comp hnorm
  have hsmall : ∀ᶠ x in nhds q,
      ‖Input1DiskCoreLocal059.planar (‖x‖⁻¹ • x)‖ < r :=
    hplan.norm.eventually (gt_mem_nhds hpr)
  have hheight : ∀ᶠ x : Space in nhds q, 0 < x 2 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds hq
  have hagree : (fun x : Space => ‖x‖ ^ (-lambda) • frame (-1) (‖x‖⁻¹ • x)
        (H ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(‖x‖⁻¹ • x) 0, (‖x‖⁻¹ • x) 1])))
      =ᶠ[nhds q] (fun x : Space => ‖x‖ ^ (-lambda) •
        ambientExtension (UinvCore xi) (‖x‖⁻¹ • x)) := by
    filter_upwards [hsmall, hheight] with x hx hxh
    have hx0 : x ≠ 0 := by intro h; simpa [h] using hxh
    let s : Sphere := ⟨‖x‖⁻¹ • x, by
      simpa only [Metric.mem_sphere, dist_zero_right] using normalized_norm x hx0⟩
    have hs : s ∈ upper := normalized_upper x hxh
    have hsEq := hxi s hs hx
    have hv := ambientExtension_restrict (UinvCore xi) s
    change _ = ‖x‖ ^ (-lambda) • ambientExtension (UinvCore xi) s.val
    rw [hv]
    change _ = ‖x‖ ^ (-lambda) • frame (-1) s.val (xi.val s)
    rw [hsEq]
    rfl
  rw [Xi2_germ hagree, Input1ConeIdentity061.Xi2_homogeneous lambda xi q hq0 p rfl,
    heigen, sub_self, smul_zero]

end Input1ConeEquation061

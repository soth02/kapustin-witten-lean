import KerRealSourceBindCore717
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false
noncomputable section
namespace KWKerRealSourceBindCore717
open Set MeasureTheory Filter Metric
open scoped Topology Pointwise ENNReal ContDiff

instance area_isFinite : IsFiniteMeasure area := area_finite

theorem core_continuous (xi : Core) : Continuous xi.val := by
  have h : Continuous (fun p : Sphere => ambientExtension xi p.val) :=
    (ambientExtension_smooth xi).continuous.comp continuous_subtype_val
  exact h.congr (fun p => ambientExtension_restrict xi p)

theorem core_hardy_continuous (xi : Core) :
    Continuous (fun p : Sphere => (tau p)⁻¹ • xi.val p) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : tau p = 0
  · have hout : p ∉ tsupport xi.val := by
      intro hs
      have hpos := xi.property.2.2 hs
      change 0 < tau p at hpos
      rw [hp] at hpos
      exact (lt_irrefl 0) hpos
    have hz : xi.val =ᶠ[𝓝 p] 0 := not_mem_tsupport_iff_eventuallyEq.mp hout
    have hz' : (fun q : Sphere => (tau q)⁻¹ • xi.val q) =ᶠ[𝓝 p] 0 := by
      filter_upwards [hz] with q hq
      simp only [Pi.zero_apply] at hq ⊢
      rw [hq, smul_zero]
    exact continuousAt_const.congr hz'.symm
  · exact (continuous_tau.continuousAt.inv₀ hp).smul (core_continuous xi).continuousAt

theorem mass2_integrable (xi : Core) : Integrable (fun p => ‖xi.val p‖^2) area :=
  ((core_continuous xi).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem hardy2_integrable (xi : Core) :
    Integrable (fun p => ‖(tau p)⁻¹ • xi.val p‖^2) area :=
  ((core_hardy_continuous xi).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The radial component of the actual m=2 connection vanishes. This is a
pointwise model fact, not an additional literature premise. -/
theorem connection_radial_zero (p : Sphere) : connection p p.val = 0 := by
  have h : p.val 0 * p.val 1 - p.val 1 * p.val 0 = 0 := by ring
  simp only [connection, h, zero_div, zero_smul]

/-- Positivity of round area on a nonempty relatively open sphere patch.
Proof uses Mathlib's exact cone definition of toSphere (not an assumed
IsOpenPosMeasure instance). Technique: angular-005, independently checked here. -/
theorem roundArea_pos_of_isOpen {s : Set Sphere} (hs : IsOpen s)
    (hne : s.Nonempty) : 0 < roundArea s := by
  obtain ⟨U, hU, hUs⟩ := isOpen_induced_iff.mp hs
  have himg : ((↑) : Sphere → Space) '' s = sphere (0 : Space) 1 ∩ U := by
    rw [← hUs]; exact Subtype.image_preimage_coe _ _
  let cone : Set Space := ({x | x ≠ 0} ∩
    (fun x : Space => ‖x‖⁻¹ • x) ⁻¹' U) ∩ ball 0 1
  have hcopen : IsOpen cone := by
    refine IsOpen.inter ?_ isOpen_ball
    refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ne hU
    exact (continuous_norm.continuousOn.inv₀ (fun x hx => norm_ne_zero_iff.mpr hx)).smul
      continuousOn_id
  have hcsub : cone ⊆ Ioo (0 : ℝ) 1 • (((↑) : Sphere → Space) '' s) := by
    rintro x ⟨⟨hx0, hxU⟩, hx1⟩
    rw [himg]
    refine Set.mem_smul.mpr ⟨‖x‖, ⟨norm_pos_iff.mpr hx0, mem_ball_zero_iff.mp hx1⟩,
      ‖x‖⁻¹ • x, ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0), hxU⟩, ?_⟩
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0) x
  have hcne : cone.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    have hu' : (u : Space) ∈ U := by
      have : (u : Space) ∈ ((↑) : Sphere → Space) '' s := ⟨u, hu, rfl⟩
      rw [himg] at this; exact this.2
    have hnorm : ‖(u : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hhalf : ‖(1 / 2 : ℝ) • (u : Space)‖ = 1 / 2 := by
      rw [norm_smul, hnorm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    refine ⟨(1 / 2 : ℝ) • (u : Space), ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro h
      have := congrArg norm h
      rw [hhalf, norm_zero] at this
      norm_num at this
    · change ‖(1/2 : ℝ) • (u : Space)‖⁻¹ • ((1/2 : ℝ) • (u : Space)) ∈ U
      rw [hhalf, smul_smul]
      norm_num
      exact hu'
    · rw [mem_ball_zero_iff, hhalf]; norm_num
  unfold roundArea
  rw [Measure.toSphere_apply' _ hs.measurableSet]
  refine ENNReal.mul_pos ?_ ?_
  · rw [finrank_euclideanSpace_fin]; norm_num
  · exact (lt_of_lt_of_le (hcopen.measure_pos volume hcne) (measure_mono hcsub)).ne'

theorem integral_sq_pos_of_nonzero_at_north {f : Sphere → V}
    (hc : Continuous f) (hn : f north ≠ 0) :
    0 < ∫ p : Sphere, ‖f p‖^2 ∂area := by
  have hi : Integrable (fun p => ‖f p‖^2) area :=
    (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply (integral_pos_iff_support_of_nonneg (fun p => sq_nonneg _) hi).mpr
  have hopen : IsOpen ({p : Sphere | f p ≠ 0} ∩ upper) :=
    (isOpen_ne_fun hc continuous_const).inter upper_open
  have hp := roundArea_pos_of_isOpen hopen ⟨north, hn, north_mem⟩
  have hsupport : Function.support (fun p : Sphere => ‖f p‖^2) = {p | f p ≠ 0} := by
    ext p; simp
  rw [hsupport]
  unfold area
  rw [Measure.restrict_apply' upper_open.measurableSet]
  exact hp

theorem coreWitness_mass_pos : 0 < mass2 coreWitness := by
  apply integral_sq_pos_of_nonzero_at_north (core_continuous coreWitness)
  rw [coreWitness_at_north]
  exact fibreWitness_ne

theorem coreWitness_hardy_pos : 0 < hardy2 coreWitness := by
  apply integral_sq_pos_of_nonzero_at_north (core_hardy_continuous coreWitness)
  simp only [tau_north, inv_one, one_smul, coreWitness_at_north]
  exact fibreWitness_ne

end KWKerRealSourceBindCore717

import Input2AngularActionClass332
import Input2AngularExtensionIndependence272
import Mathlib.MeasureTheory.Measure.OpenPos
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff ENNReal BigOperators
namespace Input2AngularActionDescent332

open scoped Pointwise in
/-- Positivity of the unnormalized `volume.toSphere` on nonempty relatively open subsets of
the full unit sphere (local port of the Written987 cone argument): `Ioo 0 1 • s` contains
the nonempty open cone `{x ≠ 0 | ‖x‖ < 1, ‖x‖⁻¹ • x ∈ U}`, and `finrank Euc3 = 3`. -/
theorem toSphere_pos_of_isOpen {s : Set Sphere3} (hs : IsOpen s) (hne : s.Nonempty) :
    0 < (volume : Measure Euc3).toSphere s := by
  obtain ⟨U, hU, hUs⟩ := isOpen_induced_iff.mp hs
  have himg : ((↑) : Sphere3 → Euc3) '' s = Metric.sphere (0 : Euc3) 1 ∩ U := by
    rw [← hUs]; exact Subtype.image_preimage_coe _ _
  let V : Set Euc3 :=
    ({x | x ≠ 0} ∩ (fun x : Euc3 => ‖x‖⁻¹ • x) ⁻¹' U) ∩ Metric.ball 0 1
  have hVopen : IsOpen V := by
    refine IsOpen.inter ?_ Metric.isOpen_ball
    refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ne hU
    exact (continuous_norm.continuousOn.inv₀ (fun x hx => norm_ne_zero_iff.mpr hx)).smul
      continuousOn_id
  have hVsub : V ⊆ Set.Ioo (0 : ℝ) 1 • (((↑) : Sphere3 → Euc3) '' s) := by
    rintro x ⟨⟨hx0, hxU⟩, hx1⟩
    have hx0' : x ≠ 0 := hx0
    rw [himg]
    refine Set.mem_smul.mpr ⟨‖x‖, ⟨norm_pos_iff.mpr hx0', mem_ball_zero_iff.mp hx1⟩,
      ‖x‖⁻¹ • x, ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0'), hxU⟩, ?_⟩
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0') x
  have hVne : V.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    have hu' : (u : Euc3) ∈ U := by
      have : (u : Euc3) ∈ ((↑) : Sphere3 → Euc3) '' s := ⟨u, hu, rfl⟩
      rw [himg] at this; exact this.2
    have hnorm : ‖(u : Euc3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hhalf : ‖(1 / 2 : ℝ) • (u : Euc3)‖ = 1 / 2 := by
      rw [norm_smul, hnorm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    refine ⟨(1 / 2 : ℝ) • (u : Euc3), ⟨⟨?_, ?_⟩, ?_⟩⟩
    · show (1 / 2 : ℝ) • (u : Euc3) ≠ 0
      intro h
      have := congrArg norm h
      rw [hhalf, norm_zero] at this
      norm_num at this
    · show ‖(1 / 2 : ℝ) • (u : Euc3)‖⁻¹ • ((1 / 2 : ℝ) • (u : Euc3)) ∈ U
      rw [hhalf, smul_smul]
      norm_num
      exact hu'
    · rw [mem_ball_zero_iff, hhalf]; norm_num
  rw [Measure.toSphere_apply' _ hs.measurableSet]
  refine ENNReal.mul_pos ?_ ?_
  · rw [finrank_euclideanSpace_fin]; norm_num
  · exact (lt_of_lt_of_le (hVopen.measure_pos volume hVne) (measure_mono hVsub)).ne'

/-- Continuous fields that agree `sigmaPlus`-a.e. agree at every positive-height point. -/
theorem eq_on_pos_height_of_ae_eq {φ ψ : Sphere3 → CValue}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : φ =ᵐ[((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})] ψ)
    {u : Sphere3} (hu : 0 < (u : Euc3) (2 : Fin 3)) : φ u = ψ u := by
  by_contra hne
  have hZopen : IsOpen {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)} :=
    isOpen_lt continuous_const
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val)
  have hopen : IsOpen ({n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)} ∩ {x | φ x ≠ ψ x}) :=
    hZopen.inter (isOpen_ne_fun hφ hψ)
  have hpos := toSphere_pos_of_isOpen hopen ⟨u, hu, hne⟩
  have h0 : ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) {x | ¬ φ x = ψ x} = 0 := ae_iff.mp h
  rw [Measure.restrict_apply' Input2AngularActionClass332.measurableSet_pos_height,
    Set.inter_comm] at h0
  exact hpos.ne' h0

theorem full_action_ae_descent
    (f g : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g)
    (hKf : tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (hKg : tsupport (fun n : Sphere3 => g (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (heq : (fun n : Sphere3 => f (n : Euc3)) =ᵐ[
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})]
      (fun n : Sphere3 => g (n : Euc3))) :
    let sigmaPlus : Measure Sphere3 := ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    let action : (Euc3 → CValue) → Euc3 → CValue := fun h q =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
          (fderiv ℝ h q
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => q j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
          ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1) (h q)) - h q
    let af : Sphere3 → CValue := fun n => action f (n : Euc3)
    let ag : Sphere3 → CValue := fun n => action g (n : Euc3)
    (af =ᵐ[sigmaPlus] ag) ∧
      ∃ (haf : MemLp af 2 sigmaPlus) (hag : MemLp ag 2 sigmaPlus),
        haf.toLp af = hag.toLp ag := by
  intro sigmaPlus action af ag
  have hcf : Continuous (fun n : Sphere3 => f (n : Euc3)) :=
    hf.continuous.comp continuous_subtype_val
  have hcg : Continuous (fun n : Sphere3 => g (n : Euc3)) :=
    hg.continuous.comp continuous_subtype_val
  -- pointwise agreement on Z, derived from the actual restricted measure
  have hpt : ∀ eta : Sphere3, 0 < (eta : Euc3) (2 : Fin 3) →
      f (eta : Euc3) = g (eta : Euc3) := fun eta heta =>
    eq_on_pos_height_of_ae_eq hcf hcg heq heta
  have hpoint : ∀ n : Sphere3, 0 < (n : Euc3) (2 : Fin 3) → af n = ag n := by
    intro n hn
    have hL := Input2AngularExtensionIndependence272.angular_principal_extension_independent
      n hn f g (hf.differentiable (by simp) _) (hg.differentiable (by simp) _) hpt
    have hv : f (n : Euc3) = g (n : Euc3) := hpt n hn
    simp only [af, ag, action]
    rw [hv]
    congr 2
  have hae : af =ᵐ[sigmaPlus] ag := by
    filter_upwards [ae_restrict_mem Input2AngularActionClass332.measurableSet_pos_height]
      with n hn
    exact hpoint n hn
  have haf : MemLp af 2 sigmaPlus :=
    (Input2AngularActionClass332.full_action_class f hf hKf).1
  have hag : MemLp ag 2 sigmaPlus :=
    (Input2AngularActionClass332.full_action_class g hg hKg).1
  exact ⟨hae, haf, hag, MemLp.toLp_congr haf hag hae⟩

end Input2AngularActionDescent332

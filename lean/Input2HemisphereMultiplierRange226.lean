import Input2AnnularAngularCurry224
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal
namespace Input2HemisphereMultiplierRange226

/-- Proof device (884 PROOF 1.3, 1.5): for any measure on which a height function `b ≤ 1` is
positive a.e., multiplication by `sqrt b` is a contractive complex CLM on `Lp CValue 2`, with the
canonical fibre law, injective, and with range exactly the inverse-weight `MemLp` domain. -/
theorem sqrt_multiplier_range_of_ae_pos {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (b : α → ℝ) (hb : Measurable b) (hb1 : ∀ x, b x ≤ 1) (hpos : ∀ᵐ x ∂μ, 0 < b x) :
    ∃ J : Lp CValue 2 μ →L[ℂ] Lp CValue 2 μ,
      ‖J‖ ≤ 1 ∧
      (∀ h : Lp CValue 2 μ,
        ((J h) : α → CValue) =ᵐ[μ] (fun x => Real.sqrt (b x) • ((h : α → CValue) x))) ∧
      Function.Injective J ∧
      (∀ s : Lp CValue 2 μ,
        (∃ h : Lp CValue 2 μ, J h = s) ↔
          MemLp (fun x : α =>
            if 0 < b x then (Real.sqrt (b x))⁻¹ • ((s : α → CValue) x) else 0) 2 μ) := by
  have hg_meas : Measurable fun x => Real.sqrt (b x) := hb.sqrt
  have hg_le : ∀ x, ‖Real.sqrt (b x)‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 (hb1 x)
  have hmem : ∀ h : Lp CValue 2 μ,
      MemLp (fun x => Real.sqrt (b x) • ((h : α → CValue) x)) 2 μ := fun h =>
    (Lp.memLp h).of_le (hg_meas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable h))
      (Filter.Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hg_le x))
  let Jl : Lp CValue 2 μ →ₗ[ℂ] Lp CValue 2 μ :=
    { toFun := fun h => (hmem h).toLp _
      map_add' := fun h k => by
        apply Lp.ext
        filter_upwards [(hmem (h + k)).coeFn_toLp, (hmem h).coeFn_toLp, (hmem k).coeFn_toLp,
          Lp.coeFn_add h k, Lp.coeFn_add ((hmem h).toLp _) ((hmem k).toLp _)]
          with x h1 h2 h3 h4 h5
        simp only [h1, h4, h5, Pi.add_apply, h2, h3, smul_add]
      map_smul' := fun c h => by
        rw [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [(hmem (c • h)).coeFn_toLp, (hmem h).coeFn_toLp, Lp.coeFn_smul c h,
          Lp.coeFn_smul c ((hmem h).toLp _)] with x h1 h2 h3 h4
        simp only [h1, h3, h4, Pi.smul_apply, h2]
        exact smul_comm _ _ _ }
  have hbound : ∀ h, ‖Jl h‖ ≤ 1 * ‖h‖ := fun h => by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(hmem h).coeFn_toLp] with x hx
    show ‖((hmem h).toLp _ : α → CValue) x‖ ≤ _
    rw [hx, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg_le x)
  let J : Lp CValue 2 μ →L[ℂ] Lp CValue 2 μ := Jl.mkContinuous 1 hbound
  have hfib : ∀ h : Lp CValue 2 μ,
      ((J h) : α → CValue) =ᵐ[μ] (fun x => Real.sqrt (b x) • ((h : α → CValue) x)) :=
    fun h => (hmem h).coeFn_toLp
  -- 884 PROOF 1.3 (N J_b = id): the inverse-weighted representative of `J h` is `h` a.e.
  have hinv : ∀ h : Lp CValue 2 μ,
      (fun x : α => if 0 < b x then (Real.sqrt (b x))⁻¹ • ((J h : α → CValue) x) else 0)
        =ᵐ[μ] (h : α → CValue) := fun h => by
    filter_upwards [hfib h, hpos] with x h1 h2
    rw [if_pos h2, h1, inv_smul_smul₀ (Real.sqrt_pos.2 h2).ne']
  refine ⟨J, LinearMap.mkContinuous_norm_le _ zero_le_one _, hfib, ?_, ?_⟩
  · intro h k hhk
    apply Lp.ext
    have hh := hinv h
    rw [hhk] at hh
    exact hh.symm.trans (hinv k)
  · intro s
    constructor
    · rintro ⟨h, rfl⟩
      exact (Lp.memLp h).ae_eq (hinv h).symm
    · intro hs
      refine ⟨hs.toLp _, ?_⟩
      -- 884 PROOF 1.3 (J_b N = id)
      apply Lp.ext
      filter_upwards [hfib (hs.toLp _), hs.coeFn_toLp, hpos] with x h1 h2 h3
      rw [h1, h2, if_pos h3, smul_inv_smul₀ (Real.sqrt_pos.2 h3).ne']

theorem sqrt_height_multiplier_range :
  let sigma : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
      {omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
  ∃ J : Lp CValue 2 sigma →L[ℂ] Lp CValue 2 sigma,
    ‖J‖ ≤ 1 ∧
    (∀ h : Lp CValue 2 sigma,
      ((J h) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue)
        =ᵐ[sigma]
      (fun omega =>
        Real.sqrt ((omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)) •
          ((h : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue)
            omega))) ∧
    Function.Injective J ∧
    (∀ s : Lp CValue 2 sigma,
      (∃ h : Lp CValue 2 sigma, J h = s) ↔
        MemLp
          (fun omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
            if 0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3) then
              (Real.sqrt
                ((omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)))⁻¹ •
                  ((s :
                    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue)
                    omega)
            else 0)
          2 sigma) := by
  intro sigma
  -- 884 PROOF 0.1: the height b is measurable, b ≤ 1 on the unit sphere, and b > 0 sigma-a.e.
  have hb : Measurable fun omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3) := by
    exact (measurable_pi_apply (2 : Fin 3)).comp measurable_subtype_coe
  have hb1 : ∀ omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3) ≤ 1 := fun omega => by
    have hn : ‖(omega : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      exact norm_eq_of_mem_sphere omega
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans hn.le
  have hA : MeasurableSet {omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)} :=
    measurableSet_lt measurable_const hb
  have hpos : ∀ᵐ (omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∂sigma,
      0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3) :=
    ae_restrict_mem hA
  exact sqrt_multiplier_range_of_ae_pos sigma _ hb hb1 hpos

end Input2HemisphereMultiplierRange226

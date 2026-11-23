import Input2HemisphereMultiplierRange226
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal
namespace Input2AnnularWeightedRange904

/-- 884 PROOF 4: for `R ≥ 0` and positive height `b`,
`sqrt R * sqrt b * sqrt (R / b) = R` (radial factor, multiplier, curried weight). -/
theorem sqrt_product_eq {R b : ℝ} (hR : 0 ≤ R) (hb : 0 < b) :
    Real.sqrt R * Real.sqrt b * Real.sqrt (R / b) = R := by
  rw [mul_assoc, ← Real.sqrt_mul hb.le, mul_div_cancel₀ R hb.ne', Real.mul_self_sqrt hR]

section Generic
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- 884 PROOF 3: the radial family R ↦ 1_I(R) sqrt R • J (G R) has a bounded radial
scalar (≤ sqrt r1), is dominated by sqrt r1 * ‖G R‖, is MemLp, and its `toLp` class S
satisfies the construction law a.e. and the radial L2 bound. -/
theorem radial_family (J : Lp CValue 2 μ →L[ℂ] Lp CValue 2 μ) (hJn : ‖J‖ ≤ 1)
    (G : Lp (Lp CValue 2 μ) 2 (volume : Measure ℝ)) (r0 r1 : ℝ) :
    ∃ S : Lp (Lp CValue 2 μ) 2 (volume : Measure ℝ),
      (∀ᵐ R ∂(volume : Measure ℝ), (S : ℝ → Lp CValue 2 μ) R =
        if r0 < R ∧ R < r1 then Real.sqrt R • J ((G : ℝ → Lp CValue 2 μ) R) else 0) ∧
      ‖S‖ ≤ Real.sqrt r1 * ‖G‖ := by
  have hJle : ∀ x : Lp CValue 2 μ, ‖J x‖ ≤ ‖x‖ := fun x => by
    have h := J.le_of_opNorm_le hJn x
    rwa [one_mul] at h
  obtain ⟨f, hf_def⟩ : ∃ f : ℝ → Lp CValue 2 μ, f = fun R =>
      if r0 < R ∧ R < r1 then Real.sqrt R • J ((G : ℝ → Lp CValue 2 μ) R) else 0 :=
    ⟨_, rfl⟩
  have hdom : ∀ R, ‖f R‖ ≤ Real.sqrt r1 * ‖(G : ℝ → Lp CValue 2 μ) R‖ := by
    intro R
    simp only [hf_def]
    by_cases hI : r0 < R ∧ R < r1
    · rw [if_pos hI, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg R)]
      exact mul_le_mul (Real.sqrt_le_sqrt hI.2.le) (hJle _) (norm_nonneg _)
        (Real.sqrt_nonneg _)
    · rw [if_neg hI, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hIm : MeasurableSet {R : ℝ | r0 < R ∧ R < r1} := measurableSet_Ioo
  have hφm : Measurable (fun R : ℝ => if r0 < R ∧ R < r1 then Real.sqrt R else 0) :=
    Measurable.ite hIm Real.continuous_sqrt.measurable measurable_const
  have hJGm : AEStronglyMeasurable (fun R => J ((G : ℝ → Lp CValue 2 μ) R)) volume :=
    J.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable G)
  have hfm : AEStronglyMeasurable f volume := by
    refine (hφm.aestronglyMeasurable.smul hJGm).congr (ae_of_all _ fun R => ?_)
    rw [hf_def]
    by_cases hI : r0 < R ∧ R < r1
    · simp only [if_pos hI]
    · simp only [if_neg hI, zero_smul]
  have hfmem : MemLp f 2 volume := MemLp.of_le_mul (Lp.memLp G) hfm (ae_of_all _ hdom)
  refine ⟨hfmem.toLp f, ?_, ?_⟩
  · filter_upwards [hfmem.coeFn_toLp] with R hR
    rw [hR, hf_def]
  · exact Lp.norm_le_mul_norm_of_ae_le_mul
      (hfmem.coeFn_toLp.mono fun R hR => by rw [hR]; exact hdom R)

/-- 884 PROOF 4: nested-a.e. transport of canonical representatives; on the annulus
sqrt R * sqrt b * sqrt (R / b) = R at sigma-a.e. positive height, and S = 0 off it. -/
theorem radial_fibre (J : Lp CValue 2 μ →L[ℂ] Lp CValue 2 μ) (b : α → ℝ)
    (hJfib : ∀ h : Lp CValue 2 μ, ((J h) : α → CValue) =ᵐ[μ]
      fun x => Real.sqrt (b x) • (h : α → CValue) x)
    (hpos : ∀ᵐ x ∂μ, 0 < b x)
    (G S : Lp (Lp CValue 2 μ) 2 (volume : Measure ℝ)) (r0 r1 : ℝ) (hr0 : 0 < r0)
    (v : ℝ → α → CValue)
    (hG : ∀ᵐ R ∂(volume : Measure ℝ), (((G : ℝ → Lp CValue 2 μ) R) : α → CValue) =ᵐ[μ]
      fun x => if r0 < R ∧ R < r1 then Real.sqrt (R / b x) • v R x else 0)
    (hS : ∀ᵐ R ∂(volume : Measure ℝ), (S : ℝ → Lp CValue 2 μ) R =
      if r0 < R ∧ R < r1 then Real.sqrt R • J ((G : ℝ → Lp CValue 2 μ) R) else 0) :
    ∀ᵐ R ∂(volume : Measure ℝ), (((S : ℝ → Lp CValue 2 μ) R) : α → CValue) =ᵐ[μ]
      fun x => if r0 < R ∧ R < r1 then R • v R x else 0 := by
  filter_upwards [hS, hG] with R hSR hGR
  rw [hSR]
  by_cases hI : r0 < R ∧ R < r1
  · simp only [if_pos hI] at hGR ⊢
    filter_upwards [Lp.coeFn_smul (Real.sqrt R) (J ((G : ℝ → Lp CValue 2 μ) R)),
      hJfib ((G : ℝ → Lp CValue 2 μ) R), hGR, hpos] with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, h3, smul_smul, smul_smul,
      sqrt_product_eq (hr0.trans hI.1).le h4]
  · simp only [if_neg hI]
    filter_upwards [Lp.coeFn_zero CValue 2 μ] with x h1
    exact h1

/-- 884 PROOF 5 with 901's exact range criterion: S R = J (1_I(R) sqrt R • G R)
(real scalar moved through the complex CLM), hence the inverse-weight MemLp. -/
theorem radial_range (J : Lp CValue 2 μ →L[ℂ] Lp CValue 2 μ) (b : α → ℝ)
    (hJrange : ∀ s : Lp CValue 2 μ, (∃ h : Lp CValue 2 μ, J h = s) ↔
      MemLp (fun x => if 0 < b x then (Real.sqrt (b x))⁻¹ • (s : α → CValue) x else 0) 2 μ)
    (G S : Lp (Lp CValue 2 μ) 2 (volume : Measure ℝ)) (r0 r1 : ℝ)
    (hS : ∀ᵐ R ∂(volume : Measure ℝ), (S : ℝ → Lp CValue 2 μ) R =
      if r0 < R ∧ R < r1 then Real.sqrt R • J ((G : ℝ → Lp CValue 2 μ) R) else 0) :
    ∀ᵐ R ∂(volume : Measure ℝ), MemLp (fun x => if 0 < b x then
      (Real.sqrt (b x))⁻¹ • (((S : ℝ → Lp CValue 2 μ) R) : α → CValue) x else 0) 2 μ := by
  filter_upwards [hS] with R hSR
  refine (hJrange _).mp ?_
  by_cases hI : r0 < R ∧ R < r1
  · refine ⟨Real.sqrt R • (G : ℝ → Lp CValue 2 μ) R, ?_⟩
    rw [hSR, if_pos hI]
    exact J.map_smul_of_tower _ _
  · exact ⟨0, by rw [hSR, if_neg hI, map_zero]⟩

end Generic

set_option maxHeartbeats 800000 in
theorem actual_annular_weighted_range
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (c r0 r1 : ℝ) (hc : c = d.a ∨ c = -d.a)
    (hr0 : 0 < r0) (hr01 : r0 < r1)
    (hsep : r1 < 2 * |d.a| ∨ d.a = 0) :
  let sigma : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
      {omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
  ∃ (J : Lp CValue 2 sigma →L[ℂ] Lp CValue 2 sigma)
    (G S : Lp (Lp CValue 2 sigma) 2 (volume : Measure ℝ)),
    ‖J‖ ≤ 1 ∧ Function.Injective J ∧
    (∀ h : Lp CValue 2 sigma,
      ((J h) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue) =ᵐ[sigma]
        (fun omega => Real.sqrt ((omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)) •
          ((h : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue) omega))) ∧
    (∀ᵐ R ∂(volume : Measure ℝ),
      (((G : ℝ → Lp CValue 2 sigma) R) :
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue) =ᵐ[sigma]
      (fun omega => if r0 < R ∧ R < r1 then
        Real.sqrt (R / (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)) •
          (((u : Carrier muX) : X3 → CValue) (fun j : Fin 3 =>
            (if j = 0 then c else 0) + R * (omega : EuclideanSpace ℝ (Fin 3)) j))
        else 0)) ∧
    (∀ᵐ R ∂(volume : Measure ℝ),
      (S : ℝ → Lp CValue 2 sigma) R =
        if r0 < R ∧ R < r1 then
          Real.sqrt R • J ((G : ℝ → Lp CValue 2 sigma) R) else 0) ∧
    (∀ᵐ R ∂(volume : Measure ℝ),
      (((S : ℝ → Lp CValue 2 sigma) R) :
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue) =ᵐ[sigma]
      (fun omega => if r0 < R ∧ R < r1 then
        R • (((u : Carrier muX) : X3 → CValue) (fun j : Fin 3 =>
          (if j = 0 then c else 0) + R * (omega : EuclideanSpace ℝ (Fin 3)) j))
        else 0)) ∧
    (∀ᵐ R ∂(volume : Measure ℝ),
      MemLp (fun omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        if 0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3) then
          (Real.sqrt ((omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)))⁻¹ •
            ((((S : ℝ → Lp CValue 2 sigma) R) :
              (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue) omega)
        else 0) 2 sigma) ∧
    ‖S‖ ≤ Real.sqrt r1 * ‖G‖ := by
  intro sigma
  -- 901: the square-root-height multiplier J (contraction, fibre law, injectivity, range).
  obtain ⟨J, hJn, hJfib, hJinj, hJrange⟩ :=
    Input2HemisphereMultiplierRange226.sqrt_height_multiplier_range
  -- 898: the actual annular angular family G at the SAME d, hs, u, c, r0, r1.
  obtain ⟨G, hG⟩ :=
    Input2AnnularAngularCurry212.actual_annular_angular_curry d hs u c r0 r1 hc hr0 hr01 hsep
  -- the height b = omega 2 is positive sigma-a.e.
  have hb : Measurable fun omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3) :=
    (measurable_pi_apply (2 : Fin 3)).comp measurable_subtype_coe
  have hpos : ∀ᵐ (omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∂sigma,
      0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3) :=
    ae_restrict_mem (measurableSet_lt measurable_const hb)
  obtain ⟨S, hcons, hnorm⟩ := radial_family sigma J hJn G r0 r1
  exact ⟨J, G, S, hJn, hJinj, hJfib, hG, hcons,
    radial_fibre sigma J (fun omega => (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3))
      hJfib hpos G S r0 r1 hr0
      (fun R omega => ((u : Carrier muX) : X3 → CValue) (fun j : Fin 3 =>
        (if j = 0 then c else 0) + R * (omega : EuclideanSpace ℝ (Fin 3)) j)) hG hcons,
    radial_range sigma J (fun omega => (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3))
      hJrange G S r0 r1 hcons, hnorm⟩

end Input2AnnularWeightedRange904

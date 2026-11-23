import Input2MemSmooth549
import Input2AngularCoreSubmodule336
import CirclePairing1416

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Input2MemProject549

/-- Pairing with the circle projection passes through the interval integral (innerSL). -/
theorem inner_project {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (U : ℝ → H →L[ℂ] H) (hc : ∀ x, Continuous (fun s => U s x)) (k : ℤ) (x w : H) :
    ⟪w, CirclePairing1416.project U k x⟫_ℂ =
      ∫ s in (0 : ℝ)..(2 * Real.pi), ⟪w, CirclePairing1416.phase (-k) s • U s x⟫_ℂ := by
  have hx := (CirclePairing1416.integrand_continuous U hc k x).intervalIntegrable
    (μ := volume) (a := 0) (b := 2 * Real.pi)
  unfold CirclePairing1416.project
  change (innerSL ℂ w) (∫ s in (0 : ℝ)..(2 * Real.pi),
    CirclePairing1416.phase (-k) s • U s x) = _
  rw [← (innerSL ℂ w).intervalIntegral_comp_comm hx]
  simp only [innerSL_apply]

/-- Joint continuity of the averaged integrand `(s, y) ↦ phase (-k) s • W s (f (rot s y))`. -/
theorem joint_continuous (W : ℝ → CValue →L[ℂ] CValue)
    (hWj : ContDiff ℝ ∞ (fun p : ℝ × CValue => W p.1 p.2))
    (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) (k : ℤ) :
    Continuous (fun p : ℝ × Euc3 =>
      CirclePairing1416.phase (-k) p.1 • W p.1 (f (Input2MemSmooth549.rot p.1 p.2))) := by
  have h0 : Continuous (fun p : ℝ × Euc3 => (p.1, f (Input2MemSmooth549.rot p.1 p.2))) :=
    continuous_fst.prodMk (hf.continuous.comp Input2MemSmooth549.contDiff_rot.continuous)
  have h1 : Continuous (fun p : ℝ × Euc3 => W p.1 (f (Input2MemSmooth549.rot p.1 p.2))) :=
    hWj.continuous.comp h0
  exact ((CirclePairing1416.phase_continuous (-k)).comp continuous_fst).smul h1

/-- Partial deliverable (contract 556): the pairing identity
`⟪w, project U k u⟫ = ⟪w, toLp F⟫` for every `w`, proved by Fubini on `Sphere3 × [0, 2π]`
(never inferred from smoothness of `F`). -/
theorem pairing_identity
    (rho : ℝ → Sphere3 → Sphere3) (hrhoc : ∀ s : ℝ, Continuous (rho s))
    (hmp : ∀ s : ℝ, MeasurePreserving (rho s)
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hrho : ∀ (s : ℝ) (n : Sphere3),
      (rho s n : Euc3) 0 = Real.cos s * (n : Euc3) 0 + Real.sin s * (n : Euc3) 1 ∧
      (rho s n : Euc3) 1 = -(Real.sin s * (n : Euc3) 0) + Real.cos s * (n : Euc3) 1 ∧
      (rho s n : Euc3) 2 = (n : Euc3) 2)
    (W : ℝ → CValue →L[ℂ] CValue)
    (hWj : ContDiff ℝ ∞ (fun p : ℝ × CValue => W p.1 p.2))
    (U : ℝ → Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) →L[ℂ]
      Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hU : ∀ (s : ℝ) (f : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})),
      U s f =ᵐ[(volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}] fun x => W s (f (rho s x)))
    (hc : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}), Continuous (fun s : ℝ => U s x))
    (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f)
    (hKf : tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (k : ℤ)
    (hFi : MemLp (fun n : Sphere3 => ∫ s in (0 : ℝ)..(2 * Real.pi),
        CirclePairing1416.phase (-k) s • W s (f (Input2MemSmooth549.rot s (n : Euc3)))) 2
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) :
    ⟪w, CirclePairing1416.project U k (hi.toLp (fun n : Sphere3 => f (n : Euc3)))⟫_ℂ =
      ⟪w, hFi.toLp (fun n : Sphere3 => ∫ s in (0 : ℝ)..(2 * Real.pi),
        CirclePairing1416.phase (-k) s • W s (f (Input2MemSmooth549.rot s (n : Euc3))))⟫_ℂ := by
  have hJ := joint_continuous W hWj f hf k
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- the rotation `rho s` agrees with the ambient `rot s` on the sphere (1476 supplier)
  have hrep : ∀ (s : ℝ) (n : Sphere3),
      W s (f (Input2MemSmooth549.rot s (n : Euc3))) = W s (f (rho s n : Euc3)) := fun s n =>
    (Input2CircleRotatedField464.rotated_field_admissible (Real.cos s) (Real.sin s) (rho s)
      (hrhoc s) (hrho s) (W s) f hf hKf
      (fun y => W s (f (Input2MemSmooth549.rot s y))) (fun _ => rfl)).2.2 n
  -- right side, one angle at a time (the 1480 a.e. identification)
  have hR : ∀ s : ℝ,
      ⟪w, CirclePairing1416.phase (-k) s • U s (hi.toLp (fun n : Sphere3 => f (n : Euc3)))⟫_ℂ =
        ∫ n, ⟪(w : Sphere3 → CValue) n, CirclePairing1416.phase (-k) s •
          W s (f (Input2MemSmooth549.rot s (n : Euc3)))⟫_ℂ
          ∂((volume : Measure Euc3).toSphere.restrict
            {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) := by
    intro s
    rw [L2.inner_def]
    have hpull := (hmp s).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp hi)
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (CirclePairing1416.phase (-k) s)
      (U s (hi.toLp (fun n : Sphere3 => f (n : Euc3)))),
      hU s (hi.toLp (fun n : Sphere3 => f (n : Euc3))), hpull] with n h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, Pi.smul_apply, h2, hrep s n]
    simp only [h3]
  -- left side: pointwise interchange of the inner product and the interval integral
  have hL : ⟪w, hFi.toLp (fun n : Sphere3 => ∫ s in (0 : ℝ)..(2 * Real.pi),
        CirclePairing1416.phase (-k) s • W s (f (Input2MemSmooth549.rot s (n : Euc3))))⟫_ℂ =
      ∫ n, (∫ s in (0 : ℝ)..(2 * Real.pi), ⟪(w : Sphere3 → CValue) n,
          CirclePairing1416.phase (-k) s • W s (f (Input2MemSmooth549.rot s (n : Euc3)))⟫_ℂ)
        ∂((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hFi] with n hn
    rw [hn]
    have hint : IntervalIntegrable (fun s : ℝ => CirclePairing1416.phase (-k) s •
        W s (f (Input2MemSmooth549.rot s (n : Euc3)))) volume 0 (2 * Real.pi) :=
      (hJ.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    change (innerSL ℂ ((w : Sphere3 → CValue) n)) (∫ s in (0 : ℝ)..(2 * Real.pi),
      CirclePairing1416.phase (-k) s • W s (f (Input2MemSmooth549.rot s (n : Euc3)))) = _
    rw [← (innerSL ℂ ((w : Sphere3 → CValue) n)).intervalIntegral_comp_comm hint]
    simp only [innerSL_apply]
  -- Fubini on Sphere3 × (0, 2π]
  have hwL1 : Integrable (fun n => ‖(w : Sphere3 → CValue) n‖)
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) :=
    ((Lp.memLp w).integrable one_le_two).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : Euc3) 1)).exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Metric.sphere (0 : Euc3) 1) hJ.continuousOn
  have hint2 : Integrable (Function.uncurry fun (n : Sphere3) (s : ℝ) =>
      ⟪(w : Sphere3 → CValue) n, CirclePairing1416.phase (-k) s •
        W s (f (Input2MemSmooth549.rot s (n : Euc3)))⟫_ℂ)
      (((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    refine Integrable.mono' (hwL1.mul_prod (integrable_const C)) ?_ ?_
    · refine (Lp.aestronglyMeasurable w).fst.inner ?_
      exact (hJ.comp (continuous_snd.prodMk
        (continuous_subtype_val.comp continuous_fst))).aestronglyMeasurable
    · have hae : ∀ᵐ p ∂(((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}).prod
          (volume.restrict (Set.Ioc 0 (2 * Real.pi)))),
          p.2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        rw [Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Icc)]
        exact Filter.Eventually.of_forall fun _ =>
          (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Set.Ioc_subset_Icc_self hs
      filter_upwards [hae] with p hp
      change ‖⟪(w : Sphere3 → CValue) p.1, CirclePairing1416.phase (-k) p.2 •
        W p.2 (f (Input2MemSmooth549.rot p.2 (p.1 : Euc3)))⟫_ℂ‖ ≤ ‖(w : Sphere3 → CValue) p.1‖ * C
      calc _ ≤ ‖(w : Sphere3 → CValue) p.1‖ * ‖CirclePairing1416.phase (-k) p.2 •
            W p.2 (f (Input2MemSmooth549.rot p.2 (p.1 : Euc3)))‖ := norm_inner_le_norm _ _
        _ ≤ ‖(w : Sphere3 → CValue) p.1‖ * C :=
          mul_le_mul_of_nonneg_left (hC (p.2, (p.1 : Euc3)) ⟨hp, p.1.2⟩) (norm_nonneg _)
  rw [inner_project U hc k _ w, hL]
  simp only [hR]
  simp only [intervalIntegral.integral_of_le h2π]
  exact (integral_integral_swap hint2).symm

theorem polefree_project_mem
    (rho : ℝ → Sphere3 → Sphere3) (hrhoc : ∀ s : ℝ, Continuous (rho s))
    (hmp : ∀ s : ℝ, MeasurePreserving (rho s)
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hrho : ∀ (s : ℝ) (n : Sphere3),
      (rho s n : Euc3) 0 = Real.cos s * (n : Euc3) 0 + Real.sin s * (n : Euc3) 1 ∧
      (rho s n : Euc3) 1 = -(Real.sin s * (n : Euc3) 0) + Real.cos s * (n : Euc3) 1 ∧
      (rho s n : Euc3) 2 = (n : Euc3) 2)
    (W : ℝ → CValue →L[ℂ] CValue)
    (hWj : ContDiff ℝ ∞ (fun p : ℝ × CValue => W p.1 p.2))
    (U : ℝ → Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) →L[ℂ]
      Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hU : ∀ (s : ℝ) (f : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})),
      U s f =ᵐ[(volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}] fun x => W s (f (rho s x)))
    (hc : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}), Continuous (fun s : ℝ => U s x))
    (C0 : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (hC0 : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      x ∈ C0 ↔ ∃ f : Euc3 → CValue,
        (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3) ∧ (n : Euc3) (2 : Fin 3) < 1}) ∧
        ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
            ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
          hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x) :
    ∀ (k : ℤ) (u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})),
      u ∈ C0 → CirclePairing1416.project U k u ∈ C0 := by
  intro k u hu
  obtain ⟨f, ⟨hf, hKf⟩, hi, rfl⟩ := (hC0 u).mp hu
  have hKf0 : tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)} := fun n hn => (hKf hn).1
  obtain ⟨hFs, hFK⟩ := Input2MemSmooth549.polefree_average_smooth W hWj f hf hKf k
    (fun y => ∫ s in (0 : ℝ)..(2 * Real.pi),
      CirclePairing1416.phase (-k) s • W s (f (Input2MemSmooth549.rot s y))) (fun _ => rfl)
  have hFi := Input2AngularCoreSubmodule336.smooth_restriction_memLp _ hFs
  refine (hC0 _).mpr ⟨_, ⟨hFs, hFK⟩, hFi, ?_⟩
  exact ext_inner_left ℂ fun w =>
    (pairing_identity rho hrhoc hmp hrho W hWj U hU hc f hf hKf0 hi k hFi w).symm

end Input2MemProject549

import Input2CanonicalAmbientRadial229
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal
namespace Input2AmbientPolarProduct243

/-- Lemma N (923 PROOF §3): any `muX`-almost-everywhere property on `X3` pulls back to
`((volume : Measure ℝ).prod sigma)`-almost-everywhere on the positive-radius ray `0 < z.1`. -/
theorem ae_polar_pullback (c : ℝ) {p : X3 → Prop} (hp : ∀ᵐ x ∂muX, p x) :
    let Sigma := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let sigma : Measure Sigma :=
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
        {omega : Sigma | 0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}
    let point : ℝ → Sigma → X3 := fun R omega j =>
      (if j = 0 then c else 0) + R * (omega : EuclideanSpace ℝ (Fin 3)) j
    ∀ᵐ z ∂((volume : Measure ℝ).prod sigma), 0 < z.1 → p (point z.1 z.2) := by
  intro Sigma sigma point
  haveI hsig : IsFiniteMeasure sigma := by
    show IsFiniteMeasure ((((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
      {omega : Sigma | 0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    infer_instance
  let N : Set X3 := toMeasurable muX {x : X3 | ¬ p x}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable muX {x : X3 | ¬ p x}
  have hN_sub : {x : X3 | ¬ p x} ⊆ N := subset_toMeasurable muX {x : X3 | ¬ p x}
  have hpN : ∀ᵐ x ∂muX, x ∉ N := by
    rw [ae_iff]
    have hset : {x : X3 | ¬ x ∉ N} = N := by
      ext x
      simp
    rw [hset, measure_toMeasurable]
    exact ae_iff.mp hp
  have hP := Input2HalfSpacePolar209.halfSpace_polar_measure_preserving c
  have h1 : ∀ᵐ z : Sigma × Ioi (0 : ℝ) ∂(sigma.prod (Measure.volumeIoiPow 2)),
      point (z.2 : ℝ) z.1 ∉ N :=
    hP.quasiMeasurePreserving.ae hpN
  let nu : Measure (Ioi (0 : ℝ)) :=
    Measure.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (volume : Measure ℝ)
  haveI hnu_sf : SigmaFinite nu :=
    SigmaFinite.of_map nu measurable_subtype_coe.aemeasurable
      (by rw [map_comap_subtype_coe measurableSet_Ioi]; infer_instance)
  have hdens : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ 2)) :=
    (measurable_subtype_coe.pow_const 2).ennreal_ofReal
  have h1' :
      ∀ᵐ z : Sigma × Ioi (0 : ℝ) ∂
        (sigma.prod nu).withDensity
          (fun z : Sigma × Ioi (0 : ℝ) => ENNReal.ofReal ((z.2 : ℝ) ^ 2)),
      point (z.2 : ℝ) z.1 ∉ N := by
    rw [← prod_withDensity_right hdens]
    exact h1
  have h2 : ∀ᵐ z : Sigma × Ioi (0 : ℝ) ∂(sigma.prod nu), point (z.2 : ℝ) z.1 ∉ N := by
    have h1'' := (ae_withDensity_iff (hdens.comp measurable_snd)).mp h1'
    filter_upwards [h1''] with z hz
    exact hz (ENNReal.ofReal_pos.mpr (pow_pos z.2.2 2)).ne'
  have hq : MeasurableSet {w : Sigma × ℝ | point w.2 w.1 ∉ N} :=
    hN_meas.compl.preimage
      ((Input2WholeBallAmbientPolar229.measurable_polar_point c).comp measurable_swap)
  have hmap_eq :
      Measure.map (Prod.map (id : Sigma → Sigma) (Subtype.val : Ioi (0 : ℝ) → ℝ))
        (sigma.prod nu) =
        sigma.prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) := by
    rw [← Measure.map_prod_map sigma nu measurable_id measurable_subtype_coe,
      Measure.map_id, map_comap_subtype_coe measurableSet_Ioi]
  have h3 : ∀ᵐ w : Sigma × ℝ ∂(sigma.prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))),
      point w.2 w.1 ∉ N := by
    rw [← hmap_eq]
    exact (ae_map_iff (measurable_id.prodMap measurable_subtype_coe).aemeasurable hq).mpr h2
  have h4 : ∀ᵐ z : ℝ × Sigma ∂(((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod sigma),
      point z.1 z.2 ∉ N :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h3
  have h5 : ∀ᵐ z : ℝ × Sigma ∂((volume : Measure ℝ).prod sigma),
      z ∈ Ioi (0 : ℝ) ×ˢ (Set.univ : Set Sigma) → point z.1 z.2 ∉ N := by
    rw [← ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ),
      ← Measure.restrict_prod_eq_prod_univ]
    exact h4
  filter_upwards [h5] with z hz hz1
  have hnotN : point z.1 z.2 ∉ N := hz ⟨hz1, trivial⟩
  exact Classical.byContradiction (fun hnp => hnotN (hN_sub hnp))

theorem exists_complex_product_polar_map (c rho : ℝ) (hrho : 0 < rho) :
  let Sigma := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let sigma : Measure Sigma :=
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
      {omega : Sigma | 0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}
  let point : ℝ → Sigma → X3 := fun R omega j =>
    (if j = 0 then c else 0) + R * (omega : EuclideanSpace ℝ (Fin 3)) j
  let B : Set X3 :=
    {x | 0 < (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
      (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2 < rho ^ 2}
  ∃ J : Carrier muX →L[ℂ] Lp CValue 2 ((volume : Measure ℝ).prod sigma),
    ‖J‖ ≤ 1 ∧
    ∀ g : Carrier muX,
      (((J g : Lp CValue 2 ((volume : Measure ℝ).prod sigma)) :
          ℝ × Sigma → CValue) =ᵐ[(volume : Measure ℝ).prod sigma]
        (fun z => if 0 < z.1 ∧ z.1 < rho then
          z.1 • (g : X3 → CValue) (point z.1 z.2) else 0)) ∧
      Integrable (fun x => ‖(g : X3 → CValue) x‖ ^ 2) (muX.restrict B) ∧
      ‖J g‖ ^ 2 = ∫ x in B, ‖(g : X3 → CValue) x‖ ^ 2 ∂muX := by
  intro Sigma sigma point B
  let F : Carrier muX → ℝ × Sigma → CValue := fun g z =>
    if 0 < z.1 ∧ z.1 < rho then
      z.1 • (g : X3 → CValue) (point z.1 z.2)
    else 0
  have hW : ∀ g : Carrier muX,
      MemLp (F g) 2 ((volume : Measure ℝ).prod sigma) ∧
        (∫⁻ z, ENNReal.ofReal (‖F g z‖ ^ 2) ∂((volume : Measure ℝ).prod sigma)) =
          ∫⁻ x in B, ENNReal.ofReal (‖(g : X3 → CValue) x‖ ^ 2) ∂muX :=
    fun g => Input2WholeBallAmbientPolar229.whole_ball_polar_memLp_and_lintegral c rho hrho g
  let toJ : Carrier muX → Lp CValue 2 ((volume : Measure ℝ).prod sigma) :=
    fun g => (hW g).1.toLp (F g)
  have hlaw : ∀ g : Carrier muX,
      ((toJ g : Lp CValue 2 ((volume : Measure ℝ).prod sigma)) : ℝ × Sigma → CValue)
        =ᵐ[(volume : Measure ℝ).prod sigma] F g :=
    fun g => (hW g).1.coeFn_toLp
  have hadd : ∀ g h : Carrier muX, toJ (g + h) = toJ g + toJ h := by
    intro g h
    apply Lp.ext
    have hpt : ∀ᵐ z ∂((volume : Measure ℝ).prod sigma),
        0 < z.1 →
          ((g + h : Carrier muX) : X3 → CValue) (point z.1 z.2) =
            (g : X3 → CValue) (point z.1 z.2) + (h : X3 → CValue) (point z.1 z.2) :=
      ae_polar_pullback c (Lp.coeFn_add g h)
    filter_upwards [hlaw (g + h), Lp.coeFn_add (toJ g) (toJ h), hlaw g, hlaw h, hpt]
      with z hz_gh hz_add hz_g hz_h hz_pt
    rw [hz_gh, hz_add, Pi.add_apply, hz_g, hz_h]
    dsimp only [F]
    split_ifs with hcut
    · rw [hz_pt hcut.1, smul_add]
    · simp
  have hsmul : ∀ (a : ℂ) (g : Carrier muX), toJ (a • g) = a • toJ g := by
    intro a g
    apply Lp.ext
    have hpt : ∀ᵐ z ∂((volume : Measure ℝ).prod sigma),
        0 < z.1 →
          ((a • g : Carrier muX) : X3 → CValue) (point z.1 z.2) =
            a • (g : X3 → CValue) (point z.1 z.2) :=
      ae_polar_pullback c (Lp.coeFn_smul a g)
    filter_upwards [hlaw (a • g), Lp.coeFn_smul a (toJ g), hlaw g, hpt]
      with z hz_ag hz_smul hz_g hz_pt
    rw [hz_ag, hz_smul, Pi.smul_apply, hz_g]
    dsimp only [F]
    split_ifs with hcut
    · rw [hz_pt hcut.1, smul_comm z.1 a ((g : X3 → CValue) (point z.1 z.2))]
    · simp
  have hintU : ∀ g : Carrier muX, Integrable (fun x => ‖(g : X3 → CValue) x‖ ^ 2) muX :=
    fun g => (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have hintB : ∀ g : Carrier muX,
      Integrable (fun x => ‖(g : X3 → CValue) x‖ ^ 2) (muX.restrict B) :=
    fun g => (hintU g).restrict
  have hnorm : ∀ g : Carrier muX,
      ‖toJ g‖ ^ 2 = ∫ x in B, ‖(g : X3 → CValue) x‖ ^ 2 ∂muX := by
    intro g
    have hFint : Integrable (fun z => ‖F g z‖ ^ 2) ((volume : Measure ℝ).prod sigma) :=
      (memLp_two_iff_integrable_sq_norm (hW g).1.1).1 (hW g).1
    have hcongr : (fun z => ‖((toJ g : Lp CValue 2 ((volume : Measure ℝ).prod sigma)) :
        ℝ × Sigma → CValue) z‖ ^ 2)
        =ᵐ[(volume : Measure ℝ).prod sigma] (fun z => ‖F g z‖ ^ 2) := by
      filter_upwards [hlaw g] with z hz
      rw [hz]
    rw [Input2CanonicalAmbientRadial229.l2_norm_sq_eq_integral (toJ g),
      integral_congr_ae hcongr,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        hFint.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (hintB g).aestronglyMeasurable,
      (hW g).2]
  have hle : ∀ g : Carrier muX, ‖toJ g‖ ≤ 1 * ‖g‖ := by
    intro g
    have hsq : ‖toJ g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      rw [hnorm g, Input2CanonicalAmbientRadial229.l2_norm_sq_eq_integral g]
      exact setIntegral_le_integral (hintU g) (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    nlinarith [norm_nonneg (toJ g), norm_nonneg g]
  let Jlin : Carrier muX →ₗ[ℂ] Lp CValue 2 ((volume : Measure ℝ).prod sigma) :=
    { toFun := toJ
      map_add' := hadd
      map_smul' := fun a g => by simpa using hsmul a g }
  let J : Carrier muX →L[ℂ] Lp CValue 2 ((volume : Measure ℝ).prod sigma) :=
    Jlin.mkContinuous 1 hle
  refine ⟨J, J.opNorm_le_bound zero_le_one hle, fun g => ⟨hlaw g, hintB g, hnorm g⟩⟩

end Input2AmbientPolarProduct243

import Input2AmbientPolarProduct243
import Input2CurryComplexCompatibility925
import Input2CanonicalAmbientRadial229
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal
namespace Input2CommonAmbientPolar243

set_option allowUnsafeReducibility true in
attribute [local reducible] Input2CurryComplexCompatibility925.sigma

theorem restricted_inner_eq_of_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : Set X3) (P : Carrier muX →L[ℂ] E)
    (hnorm_B : ∀ v : Carrier muX,
      ‖P v‖ ^ 2 = ∫ x in B, ‖(v : X3 → CValue) x‖ ^ 2 ∂muX)
    (g h : Carrier muX) :
    inner (𝕜 := ℂ) (P g) (P h) =
      ∫ x in B, inner (𝕜 := ℂ) ((g : X3 → CValue) x) ((h : X3 → CValue) x) ∂muX := by
  have hintB_inner : ∀ u w : Carrier muX,
      Integrable (fun x => inner (𝕜 := ℂ) ((u : X3 → CValue) x) ((w : X3 → CValue) x))
        (muX.restrict B) :=
    fun u w => (L2.integrable_inner (𝕜 := ℂ) u w).restrict
  obtain ⟨s2, hs2⟩ : ∃ s2 : Carrier muX → Carrier muX → ℂ,
      ∀ u w : Carrier muX,
        s2 u w = ∫ x in B, inner (𝕜 := ℂ) ((u : X3 → CValue) x) ((w : X3 → CValue) x) ∂muX :=
    ⟨_, fun _ _ => rfl⟩
  have hdiag : ∀ v : Carrier muX, inner (𝕜 := ℂ) (P v) (P v) = s2 v v := by
    intro v
    rw [hs2 v v]
    have h1 : inner (𝕜 := ℂ) (P v) (P v) = ((‖P v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    have h2 : (fun x : X3 => inner (𝕜 := ℂ) ((v : X3 → CValue) x) ((v : X3 → CValue) x)) =
        (fun x : X3 => ((‖(v : X3 → CValue) x‖ ^ 2 : ℝ) : ℂ)) := by
      funext x
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [h1, h2, integral_complex_ofReal, hnorm_B v]
  have hs2_add_left : ∀ u1 u2 w : Carrier muX, s2 (u1 + u2) w = s2 u1 w + s2 u2 w := by
    intro u1 u2 w
    rw [hs2 (u1 + u2) w, hs2 u1 w, hs2 u2 w,
      ← integral_add (hintB_inner u1 w) (hintB_inner u2 w)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add u1 u2)] with x hx
    rw [hx, Pi.add_apply, inner_add_left]
  have hs2_add_right : ∀ u w1 w2 : Carrier muX, s2 u (w1 + w2) = s2 u w1 + s2 u w2 := by
    intro u w1 w2
    rw [hs2 u (w1 + w2), hs2 u w1, hs2 u w2,
      ← integral_add (hintB_inner u w1) (hintB_inner u w2)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add w1 w2)] with x hx
    rw [hx, Pi.add_apply, inner_add_right]
  have hs2_smul_left : ∀ (a : ℂ) (u w : Carrier muX),
      s2 (a • u) w = starRingEnd ℂ a * s2 u w := by
    intro a u w
    rw [hs2 (a • u) w, hs2 u w, ← smul_eq_mul, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul a u)] with x hx
    rw [hx, Pi.smul_apply, inner_smul_left, smul_eq_mul]
  have hs2_smul_right : ∀ (a : ℂ) (u w : Carrier muX),
      s2 u (a • w) = a * s2 u w := by
    intro a u w
    rw [hs2 u (a • w), hs2 u w, ← smul_eq_mul, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul a w)] with x hx
    rw [hx, Pi.smul_apply, inner_smul_right, smul_eq_mul]
  have hquad_pol : ∀ (a11 a12 a21 a22 b11 b12 b21 b22 : ℂ),
      a11 + a12 + (a21 + a22) = b11 + b12 + (b21 + b22) →
      a11 = b11 → a22 = b22 →
      a12 + a21 = b12 + b21 := by
    intro a11 a12 a21 a22 b11 b12 b21 b22 hsum h11 h22
    linear_combination hsum - h11 - h22
  have hsym : ∀ u w : Carrier muX,
      inner (𝕜 := ℂ) (P u) (P w) + inner (𝕜 := ℂ) (P w) (P u) = s2 u w + s2 w u := by
    intro u w
    have h := hdiag (u + w)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      hs2_add_left, hs2_add_right, hs2_add_right] at h
    exact hquad_pol _ _ _ _ _ _ _ _ h (hdiag u) (hdiag w)
  have hpol_id : ∀ A B_val : ℂ,
      ((A + B_val) - Complex.I * (Complex.I * A + (-Complex.I) * B_val)) / 2 = A := by
    intro A B_val
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-A / 2 + B_val / 2) * hI2
  have h_alpha : inner (𝕜 := ℂ) (P g) (P h) + inner (𝕜 := ℂ) (P h) (P g) =
      s2 g h + s2 h g := hsym g h
  have h_beta :
      Complex.I * inner (𝕜 := ℂ) (P g) (P h) + (-Complex.I) * inner (𝕜 := ℂ) (P h) (P g) =
        Complex.I * s2 g h + (-Complex.I) * s2 h g := by
    have h := hsym g (Complex.I • h)
    rw [P.map_smul, inner_smul_right, inner_smul_left,
      hs2_smul_right, hs2_smul_left, Complex.conj_I] at h
    exact h
  rw [← hs2 g h, ← hpol_id (inner (𝕜 := ℂ) (P g) (P h)) (inner (𝕜 := ℂ) (P h) (P g)),
    h_alpha, h_beta, hpol_id (s2 g h) (s2 h g)]

theorem inner_eq_of_supported
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {B : Set X3} (hB_meas : MeasurableSet B) (P : Carrier muX →L[ℂ] E)
    (hinner_B : ∀ u w : Carrier muX,
      inner (𝕜 := ℂ) (P u) (P w) =
        ∫ x in B, inner (𝕜 := ℂ) ((u : X3 → CValue) x) ((w : X3 → CValue) x) ∂muX)
    (g h : Carrier muX)
    (hgh : (∀ᵐ x ∂muX, x ∉ B → (g : X3 → CValue) x = 0) ∨
      (∀ᵐ x ∂muX, x ∉ B → (h : X3 → CValue) x = 0)) :
    inner (𝕜 := ℂ) (P g) (P h) = inner (𝕜 := ℂ) g h := by
  have hright : ∀ u w : Carrier muX,
      (∀ᵐ x ∂muX, x ∉ B → (w : X3 → CValue) x = 0) →
      inner (𝕜 := ℂ) (P u) (P w) = inner (𝕜 := ℂ) u w := by
    intro u w hw
    have hBc_zero : ∫ x in Bᶜ,
        inner (𝕜 := ℂ) ((u : X3 → CValue) x) ((w : X3 → CValue) x) ∂muX = 0 := by
      apply integral_eq_zero_of_ae
      have hw' : ∀ᵐ x ∂(muX.restrict Bᶜ), (w : X3 → CValue) x = 0 :=
        (ae_restrict_iff' hB_meas.compl).mpr hw
      filter_upwards [hw'] with x hx
      rw [hx, inner_zero_right, Pi.zero_apply]
    have hsplit := integral_add_compl hB_meas (L2.integrable_inner (𝕜 := ℂ) u w)
    rw [hinner_B u w, L2.inner_def (𝕜 := ℂ) u w, ← hsplit, hBc_zero, add_zero]
  rcases hgh with hg | hh
  · rw [← inner_conj_symm (P g) (P h), hright h g hg, inner_conj_symm g h]
  · exact hright g h hh

theorem norm_eq_of_supported
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : Carrier muX →L[ℂ] E) (g : Carrier muX)
    (hinner_gg : inner (𝕜 := ℂ) (P g) (P g) = inner (𝕜 := ℂ) g g) :
    ‖P g‖ = ‖g‖ := by
  have hP : inner (𝕜 := ℂ) (P g) (P g) = ((‖P g‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hg : inner (𝕜 := ℂ) g g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hsq_C : ((‖P g‖ ^ 2 : ℝ) : ℂ) = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hP, hinner_gg, hg]
  have hsq : ‖P g‖ ^ 2 = ‖g‖ ^ 2 := Complex.ofReal_injective hsq_C
  rw [← Real.sqrt_sq (norm_nonneg (P g)), ← Real.sqrt_sq (norm_nonneg g), hsq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_polar_clm_and_norm (c rho : ℝ) (hrho : 0 < rho) :
    let Sigma := Input2CurryComplexCompatibility925.Sigma
    let sigma : Measure Sigma := Input2CurryComplexCompatibility925.sigma
    let K := Input2CurryComplexCompatibility925.K
    let L := Input2CurryComplexCompatibility925.L
    let point : ℝ → Sigma → X3 := fun R omega j =>
      (if j = 0 then c else 0) + R * (omega : EuclideanSpace ℝ (Fin 3)) j
    let B : Set X3 :=
      {x | 0 < (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
        (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2 < rho ^ 2}
    let law : (Carrier muX → L) → Prop := fun P =>
      ∀ g : Carrier muX, ∀ᵐ R ∂(volume : Measure ℝ),
        (((P g : ℝ → K) R) : Sigma → CValue) =ᵐ[sigma]
          (fun omega => if 0 < R ∧ R < rho then
            R • (g : X3 → CValue) (point R omega) else 0)
    ∃ P : Carrier muX →L[ℂ] L,
      law (fun g => P g) ∧
      ‖P‖ ≤ 1 ∧
      (∀ g : Carrier muX,
        Integrable (fun R => ‖(P g : ℝ → K) R‖ ^ 2) (volume : Measure ℝ) ∧
        Integrable (fun x => ‖(g : X3 → CValue) x‖ ^ 2) (muX.restrict B) ∧
        ‖P g‖ ^ 2 = (∫ R, ‖(P g : ℝ → K) R‖ ^ 2 ∂(volume : Measure ℝ)) ∧
        ‖P g‖ ^ 2 = ∫ x in B, ‖(g : X3 → CValue) x‖ ^ 2 ∂muX) := by
  intro Sigma sigma K L point B law
  haveI : SigmaFinite Input2CurryComplexCompatibility925.sigma := by
    unfold Input2CurryComplexCompatibility925.sigma
    infer_instance
  haveI : MeasurableSpace.CountablyGenerated Sigma := inferInstance
  haveI : SecondCountableTopology CValue := inferInstance
  obtain ⟨C, hC⟩ : KWSeamm280.CurryIso Input2CurryComplexCompatibility925.sigma CValue :=
    KWCurryIso292.curryIso_of
  obtain ⟨D, _hDC, hDfibre⟩ :=
    Input2CurryComplexCompatibility925.complex_curry_of_real C hC
  obtain ⟨J, hJop, hJ⟩ :=
    Input2AmbientPolarProduct243.exists_complex_product_polar_map c rho hrho
  obtain ⟨P, hPdef⟩ : ∃ P : Carrier muX →L[ℂ] L, P = D.toContinuousLinearMap.comp J :=
    ⟨_, rfl⟩
  have hPapply : ∀ g : Carrier muX, P g = D (J g) := by
    intro g
    rw [hPdef]
    rfl
  have hPnorm_eq_J : ∀ g : Carrier muX, ‖P g‖ = ‖J g‖ := by
    intro g
    rw [hPapply g]
    exact D.norm_map (J g)
  have hPlaw : law (fun g => P g) := by
    intro g
    dsimp only
    rw [hPapply g]
    have h1 := hDfibre (J g)
    have h2 := Input2CurryComplexCompatibility925.fibre_of_ae_prod
      ((J g : Input2CurryComplexCompatibility925.M) : ℝ × Sigma → CValue)
      (fun z => if 0 < z.1 ∧ z.1 < rho then z.1 • (g : X3 → CValue) (point z.1 z.2) else 0)
      (hJ g).1
    filter_upwards [h1, h2] with R hR1 hR2
    exact hR1.trans hR2
  have hPop : ‖P‖ ≤ 1 := by
    refine P.opNorm_le_bound zero_le_one (fun g => ?_)
    rw [hPnorm_eq_J g]
    exact (J.le_opNorm g).trans (mul_le_mul_of_nonneg_right hJop (norm_nonneg g))
  have hnorm_pkg : ∀ g : Carrier muX,
      Integrable (fun R => ‖(P g : ℝ → K) R‖ ^ 2) (volume : Measure ℝ) ∧
      Integrable (fun x => ‖(g : X3 → CValue) x‖ ^ 2) (muX.restrict B) ∧
      ‖P g‖ ^ 2 = (∫ R, ‖(P g : ℝ → K) R‖ ^ 2 ∂(volume : Measure ℝ)) ∧
      ‖P g‖ ^ 2 = ∫ x in B, ‖(g : X3 → CValue) x‖ ^ 2 ∂muX := by
    intro g
    refine ⟨(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (P g))).1 (Lp.memLp (P g)),
      (hJ g).2.1,
      Input2CanonicalAmbientRadial229.l2_norm_sq_eq_integral (P g),
      ?_⟩
    rw [hPnorm_eq_J g]
    exact (hJ g).2.2
  exact ⟨P, hPlaw, hPop, hnorm_pkg⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_common_ambient_polar_map (c rho : ℝ) (hrho : 0 < rho) :
  let Sigma := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let sigma : Measure Sigma :=
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
      {omega : Sigma | 0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}
  let K := Lp CValue 2 sigma
  let L := Lp K 2 (volume : Measure ℝ)
  let point : ℝ → Sigma → X3 := fun R omega j =>
    (if j = 0 then c else 0) + R * (omega : EuclideanSpace ℝ (Fin 3)) j
  let B : Set X3 :=
    {x | 0 < (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
      (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2 < rho ^ 2}
  let supported : Carrier muX → Prop := fun g =>
    ∀ᵐ x ∂muX, x ∉ B → (g : X3 → CValue) x = 0
  let law : (Carrier muX → L) → Prop := fun P =>
    ∀ g : Carrier muX, ∀ᵐ R ∂(volume : Measure ℝ),
      (((P g : ℝ → K) R) : Sigma → CValue) =ᵐ[sigma]
        (fun omega => if 0 < R ∧ R < rho then
          R • (g : X3 → CValue) (point R omega) else 0)
  ∃ P : Carrier muX →L[ℂ] L,
    law (fun g => P g) ∧
    ‖P‖ ≤ 1 ∧
    (∀ g : Carrier muX,
      Integrable (fun R => ‖(P g : ℝ → K) R‖ ^ 2) (volume : Measure ℝ) ∧
      Integrable (fun x => ‖(g : X3 → CValue) x‖ ^ 2) (muX.restrict B) ∧
      ‖P g‖ ^ 2 = (∫ R, ‖(P g : ℝ → K) R‖ ^ 2 ∂(volume : Measure ℝ)) ∧
      ‖P g‖ ^ 2 = ∫ x in B, ‖(g : X3 → CValue) x‖ ^ 2 ∂muX) ∧
    (∀ g h : Carrier muX,
      Integrable (fun R =>
        inner (𝕜 := ℂ) ((P g : ℝ → K) R) ((P h : ℝ → K) R))
        (volume : Measure ℝ) ∧
      Integrable (fun x =>
        inner (𝕜 := ℂ) ((g : X3 → CValue) x) ((h : X3 → CValue) x))
        (muX.restrict B) ∧
      inner (𝕜 := ℂ) (P g) (P h) =
        (∫ R, inner (𝕜 := ℂ) ((P g : ℝ → K) R) ((P h : ℝ → K) R)
          ∂(volume : Measure ℝ)) ∧
      inner (𝕜 := ℂ) (P g) (P h) =
        ∫ x in B, inner (𝕜 := ℂ) ((g : X3 → CValue) x) ((h : X3 → CValue) x)
          ∂muX) ∧
    (∀ g : Carrier muX, supported g → ‖P g‖ = ‖g‖) ∧
    (∀ g h : Carrier muX, supported g ∨ supported h →
      inner (𝕜 := ℂ) (P g) (P h) = inner (𝕜 := ℂ) g h) ∧
    (∀ g1 h1 g2 h2 : Carrier muX, supported h1 → supported g2 →
      inner (𝕜 := ℂ) g1 h1 = inner (𝕜 := ℂ) g2 h2 →
      inner (𝕜 := ℂ) (P g1) (P h1) = inner (𝕜 := ℂ) (P g2) (P h2)) ∧
    (∀ P' : Carrier muX → L, law P' → P' = (fun g => P g)) := by
  intro Sigma sigma K L point B supported law
  obtain ⟨P, hPlaw, hPop, hnorm_pkg⟩ := exists_polar_clm_and_norm c rho hrho
  have hinner_B : ∀ g h : Carrier muX,
      inner (𝕜 := ℂ) (P g) (P h) =
        ∫ x in B, inner (𝕜 := ℂ) ((g : X3 → CValue) x) ((h : X3 → CValue) x) ∂muX :=
    fun g h => restricted_inner_eq_of_norm_sq B P (fun v => (hnorm_pkg v).2.2.2) g h
  have hQ_meas : Measurable (fun x : X3 => (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2) :=
    (((measurable_pi_apply (0 : Fin 3)).sub measurable_const).pow_const 2 |>.add
      ((measurable_pi_apply (1 : Fin 3)).pow_const 2)).add
      ((measurable_pi_apply (2 : Fin 3)).pow_const 2)
  have hB_meas : MeasurableSet B :=
    (measurableSet_lt measurable_const hQ_meas).inter
      (measurableSet_lt hQ_meas measurable_const)
  have hpair_supp : ∀ g h : Carrier muX, supported g ∨ supported h →
      inner (𝕜 := ℂ) (P g) (P h) = inner (𝕜 := ℂ) g h :=
    fun g h hgh => inner_eq_of_supported hB_meas P hinner_B g h hgh
  have hnorm_supp : ∀ g : Carrier muX, supported g → ‖P g‖ = ‖g‖ :=
    fun g hg => norm_eq_of_supported P g (hpair_supp g g (Or.inl hg))
  refine ⟨P,
    hPlaw,
    hPop,
    hnorm_pkg,
    fun g h => ⟨L2.integrable_inner (𝕜 := ℂ) (P g) (P h),
      (L2.integrable_inner (𝕜 := ℂ) g h).restrict,
      L2.inner_def (𝕜 := ℂ) (P g) (P h),
      hinner_B g h⟩,
    hnorm_supp,
    hpair_supp,
    fun g1 h1 g2 h2 hh1 hg2 heq =>
      (hpair_supp g1 h1 (Or.inr hh1)).trans
        (heq.trans (hpair_supp g2 h2 (Or.inl hg2)).symm),
    fun P' hP' => by
      funext g
      exact Input2CurryComplexCompatibility925.fibre_unique
        (fun z : ℝ × Sigma => if 0 < z.1 ∧ z.1 < rho then
          z.1 • (g : X3 → CValue) (point z.1 z.2) else 0)
        (P' g) (P g) (hP' g) (hPlaw g)⟩
end Input2CommonAmbientPolar243

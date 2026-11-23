import Input2WholeBallAmbientPolar229
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal
noncomputable section
namespace Input2PolarNullTransport925
abbrev Sigma := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
noncomputable def sigma : Measure Sigma :=
  ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
    {omega : Sigma | 0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}
noncomputable def polarPoint (c : ℝ) (z : ℝ × Sigma) : X3 :=
  fun j => (if j = 0 then c else 0) + z.1 * (z.2 : EuclideanSpace ℝ (Fin 3)) j
noncomputable def profile (c rho : ℝ) (phi : X3 → CValue) (z : ℝ × Sigma) : CValue :=
  if 0 < z.1 ∧ z.1 < rho then z.1 • phi (polarPoint c z) else 0

instance sigma_isFiniteMeasure : IsFiniteMeasure sigma := by
  unfold sigma; infer_instance

theorem measurable_polarPoint (c : ℝ) : Measurable (polarPoint c) :=
  Input2WholeBallAmbientPolar229.measurable_polar_point c

/-- 923 PROOF §3 Lemma N, steps 1-4, for a measurable null set `M`: the weighted mass
`∫ 1_E(R,ω) R² d(volume ⊗ sigma)` equals `muX M` by the accepted 871 polar law, where
`E = {0 < R ∧ p_c(R,ω) ∈ M}`. The density `R²` is removed globally afterwards. -/
theorem weighted_mass_eq (c : ℝ) (M : Set X3) (hM : MeasurableSet M) :
    ∫⁻ z, {z : ℝ × Sigma | 0 < z.1 ∧ polarPoint c z ∈ M}.indicator
        (fun z => ENNReal.ofReal (z.1 ^ 2)) z ∂((volume : Measure ℝ).prod sigma) = muX M := by
  set E : Set (ℝ × Sigma) := {z : ℝ × Sigma | 0 < z.1 ∧ polarPoint c z ∈ M} with hEdef
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const measurable_fst).inter ((measurable_polarPoint c) hM)
  have hh : Measurable (E.indicator (fun z : ℝ × Sigma => ENNReal.ofReal (z.1 ^ 2))) :=
    ((measurable_fst.pow_const 2).ennreal_ofReal).indicator hE
  have hP := Input2HalfSpacePolar209.halfSpace_polar_measure_preserving c
  have hG : Measurable (M.indicator (1 : X3 → ℝ≥0∞)) := measurable_one.indicator hM
  have hdens : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ 2)) :=
    (measurable_subtype_coe.pow_const 2).ennreal_ofReal
  have hmeasI : ∀ omega : Sigma,
      Measurable (fun r : Ioi (0 : ℝ) =>
        M.indicator (1 : X3 → ℝ≥0∞)
          (fun j : Fin 3 => (if j = 0 then c else 0) +
            (r : ℝ) * (omega : EuclideanSpace ℝ (Fin 3)) j)) :=
    fun omega => hG.comp (hP.measurable.comp measurable_prodMk_left)
  have hsupp : ∀ omega : Sigma,
      (fun r : ℝ => E.indicator (fun z : ℝ × Sigma => ENNReal.ofReal (z.1 ^ 2)) (r, omega)).support
        ⊆ Ioi 0 := by
    intro omega r hr
    by_contra hneg
    apply hr
    have hnE : (r, omega) ∉ E := fun hmem => hneg hmem.1
    exact Set.indicator_of_not_mem hnE _
  have hpt : ∀ (omega : Sigma) (r : ℝ), 0 < r →
      E.indicator (fun z : ℝ × Sigma => ENNReal.ofReal (z.1 ^ 2)) (r, omega) =
        ENNReal.ofReal (r ^ 2) * M.indicator (1 : X3 → ℝ≥0∞) (polarPoint c (r, omega)) := by
    intro omega r hr
    by_cases hx : polarPoint c (r, omega) ∈ M
    · have hmem : (r, omega) ∈ E := ⟨hr, hx⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx]
      simp
    · have hnmem : (r, omega) ∉ E := fun h => hx h.2
      rw [Set.indicator_of_not_mem hnmem, Set.indicator_of_not_mem hx]
      simp
  have hinner : ∀ omega : Sigma,
      ∫⁻ r, E.indicator (fun z : ℝ × Sigma => ENNReal.ofReal (z.1 ^ 2)) (r, omega)
          ∂(volume : Measure ℝ) =
        ∫⁻ r, M.indicator (1 : X3 → ℝ≥0∞)
          (fun j : Fin 3 => (if j = 0 then c else 0) +
            (r : ℝ) * (omega : EuclideanSpace ℝ (Fin 3)) j) ∂(Measure.volumeIoiPow 2) := by
    intro omega
    calc ∫⁻ r, E.indicator (fun z : ℝ × Sigma => ENNReal.ofReal (z.1 ^ 2)) (r, omega)
          ∂(volume : Measure ℝ)
        = ∫⁻ r in Ioi 0, E.indicator (fun z : ℝ × Sigma => ENNReal.ofReal (z.1 ^ 2)) (r, omega) :=
          (setLIntegral_eq_of_support_subset (hsupp omega)).symm
      _ = ∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ 2) *
            M.indicator (1 : X3 → ℝ≥0∞)
              (fun j : Fin 3 => (if j = 0 then c else 0) +
                r * (omega : EuclideanSpace ℝ (Fin 3)) j) :=
          setLIntegral_congr_fun measurableSet_Ioi (ae_of_all _ fun r hr => hpt omega r hr)
      _ = ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((r : ℝ) ^ 2) *
            M.indicator (1 : X3 → ℝ≥0∞)
              (fun j : Fin 3 => (if j = 0 then c else 0) +
                (r : ℝ) * (omega : EuclideanSpace ℝ (Fin 3)) j)
            ∂(Measure.comap Subtype.val (volume : Measure ℝ)) :=
          (lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => ENNReal.ofReal (r ^ 2) *
            M.indicator (1 : X3 → ℝ≥0∞)
              (fun j : Fin 3 => (if j = 0 then c else 0) +
                r * (omega : EuclideanSpace ℝ (Fin 3)) j))).symm
      _ = ∫⁻ r, M.indicator (1 : X3 → ℝ≥0∞)
            (fun j : Fin 3 => (if j = 0 then c else 0) +
              (r : ℝ) * (omega : EuclideanSpace ℝ (Fin 3)) j) ∂(Measure.volumeIoiPow 2) :=
          (lintegral_withDensity_eq_lintegral_mul _ hdens (hmeasI omega)).symm
  calc ∫⁻ z, E.indicator (fun z : ℝ × Sigma => ENNReal.ofReal (z.1 ^ 2)) z
        ∂((volume : Measure ℝ).prod sigma)
      = ∫⁻ z, E.indicator (fun z : ℝ × Sigma => ENNReal.ofReal (z.1 ^ 2)) z.swap
          ∂(sigma.prod (volume : Measure ℝ)) :=
        (lintegral_prod_swap _).symm
    _ = ∫⁻ omega, ∫⁻ r, E.indicator (fun z : ℝ × Sigma => ENNReal.ofReal (z.1 ^ 2)) (r, omega)
          ∂(volume : Measure ℝ) ∂sigma :=
        lintegral_prod _ (hh.comp measurable_swap).aemeasurable
    _ = ∫⁻ omega, ∫⁻ r, M.indicator (1 : X3 → ℝ≥0∞)
          (fun j : Fin 3 => (if j = 0 then c else 0) +
            (r : ℝ) * (omega : EuclideanSpace ℝ (Fin 3)) j) ∂(Measure.volumeIoiPow 2) ∂sigma :=
        lintegral_congr hinner
    _ = ∫⁻ p, M.indicator (1 : X3 → ℝ≥0∞)
          (fun j : Fin 3 => (if j = 0 then c else 0) +
            ((p.2 : Ioi (0 : ℝ)) : ℝ) * (p.1 : EuclideanSpace ℝ (Fin 3)) j)
          ∂(sigma.prod (Measure.volumeIoiPow 2)) :=
        (lintegral_prod _ (hG.comp hP.measurable).aemeasurable).symm
    _ = ∫⁻ x, M.indicator (1 : X3 → ℝ≥0∞) x ∂muX :=
        hP.lintegral_comp hG
    _ = muX M := lintegral_indicator_one hM

theorem positive_ray_null_transport (c : ℝ) (N : Set X3) (hN : muX N = 0) :
    ((volume : Measure ℝ).prod sigma) {z : ℝ × Sigma | 0 < z.1 ∧ polarPoint c z ∈ N} = 0 := by
  -- measurable null hull (923 PROOF §3 step 1)
  set M := toMeasurable muX N with hMdef
  have hM : MeasurableSet M := measurableSet_toMeasurable muX N
  have hMnull : muX M = 0 := by rw [hMdef, measure_toMeasurable]; exact hN
  set E : Set (ℝ × Sigma) := {z : ℝ × Sigma | 0 < z.1 ∧ polarPoint c z ∈ M} with hEdef
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const measurable_fst).inter ((measurable_polarPoint c) hM)
  have hh : Measurable (E.indicator (fun z : ℝ × Sigma => ENNReal.ofReal (z.1 ^ 2))) :=
    ((measurable_fst.pow_const 2).ennreal_ofReal).indicator hE
  -- the weighted mass vanishes, so the weighted indicator is a.e. zero
  have hzero : E.indicator (fun z : ℝ × Sigma => ENNReal.ofReal (z.1 ^ 2))
      =ᵐ[(volume : Measure ℝ).prod sigma] 0 :=
    (lintegral_eq_zero_iff hh).1 ((weighted_mass_eq c M hM).trans hMnull)
  -- positive density on E: removal of `R²` (923 PROOF §3 step 3, done globally)
  have hEsub : E ⊆ {z | ¬ (E.indicator (fun z : ℝ × Sigma => ENNReal.ofReal (z.1 ^ 2)) z =
      (0 : ℝ × Sigma → ℝ≥0∞) z)} := by
    intro z hz
    simp only [Set.mem_setOf_eq, Pi.zero_apply]
    rw [Set.indicator_of_mem hz]
    exact ENNReal.ofReal_pos.2 (pow_pos hz.1 2) |>.ne'
  have hEnull : ((volume : Measure ℝ).prod sigma) E = 0 :=
    measure_mono_null hEsub (ae_iff.1 hzero)
  have hsub : {z : ℝ × Sigma | 0 < z.1 ∧ polarPoint c z ∈ N} ⊆ E :=
    fun z hz => ⟨hz.1, subset_toMeasurable muX N hz.2⟩
  exact measure_mono_null hsub hEnull

theorem profile_congr (c rho : ℝ) (hrho : 0 < rho)
    (phi psi : X3 → CValue) (h : phi =ᵐ[muX] psi) :
    profile c rho phi =ᵐ[(volume : Measure ℝ).prod sigma] profile c rho psi := by
  have hN : muX {x | ¬ phi x = psi x} = 0 := ae_iff.1 h
  have hnull := positive_ray_null_transport c {x | ¬ phi x = psi x} hN
  refine ae_iff.2 (measure_mono_null ?_ hnull)
  intro z hz
  simp only [Set.mem_setOf_eq] at hz ⊢
  by_contra hcon
  apply hz
  unfold profile
  by_cases hcut : 0 < z.1 ∧ z.1 < rho
  · have heq : phi (polarPoint c z) = psi (polarPoint c z) := by
      by_contra hne
      exact hcon ⟨hcut.1, hne⟩
    rw [if_pos hcut, if_pos hcut, heq]
  · rw [if_neg hcut, if_neg hcut]

end Input2PolarNullTransport925

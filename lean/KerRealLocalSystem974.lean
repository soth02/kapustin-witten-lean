import KerRealFirstLocalizationL4931
import KerRealAllPointHolder938
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff Topology BigOperators
namespace KerRealLocalSystem974
abbrev SpatialPoint := KerRealE1SymbolBridge924.Z
abbrev Four908 := KerRealE1SymbolBridge924.E
noncomputable def ball908 (c : SpatialPoint) (R : ℝ) : Set SpatialPoint :=
  {z | 0 < R ∧ (∑ j : Fin 3, (z j-c j)^2) < R^2}
abbrev principal908 := KerRealE1SymbolBridge924.principal

open KerRealSuppliedCutoffSource935

/-- `ball908 0 R` reduces to `KerRealSuppliedCutoffSource935.ball R` via `z j - 0 = z j`. -/
theorem ball908_zero (R : ℝ) : ball908 0 R = ball R := by
  simp only [ball908, ball, Pi.zero_apply, sub_zero]

/-- `principal908` is definitionally `KerRealE1SymbolBridge924.principal`. -/
theorem principal908_eq : principal908 = KerRealE1SymbolBridge924.principal := rfl

/-- The 934 gradient length for `cutoff 1` is definitionally the 924 coordinate-derivative gradient. -/
theorem gradient_one_eq (z : SpatialPoint) :
    KerRealFixedCutoffs934.gradientLength 1 z =
      Real.sqrt (∑ j : Fin 3,
        (KerRealE1SymbolBridge924.coordDeriv (KerRealFixedCutoffs934.cutoff 1) z j)^2) :=
  rfl

theorem outer_one : KerRealFixedCutoffs934.outerRadius 1 = 11/16 := by
  simp [KerRealFixedCutoffs934.outerRadius]

theorem inner_one : KerRealFixedCutoffs934.innerRadius 1 = 1/2 := by
  simp [KerRealFixedCutoffs934.innerRadius]

/-- Closed support face of `cutoff 1`, as a coordinate square-sum bound `s(q) ≤ 121/256`. -/
theorem tsupport_one_sq (q : SpatialPoint)
    (hq : q ∈ tsupport (KerRealFixedCutoffs934.cutoff 1)) :
    (∑ j : Fin 3, (q j)^2) ≤ 121/256 := by
  rw [(KerRealFixedCutoffs934.fixed_cutoff 1).2.2.2.2.1] at hq
  have hq' : KerRealFixedCutoffs934.radius q ≤ 11/16 := by
    have := hq
    simp only [Set.mem_setOf_eq, outer_one] at this
    exact this
  have h := (KerRealFixedCutoffs934.radius_le_iff q (by norm_num : (0:ℝ) ≤ 11/16)).1 hq'
  have : KerRealFixedCutoffs934.radiusSq q = ∑ j : Fin 3, (q j)^2 := rfl
  rw [this] at h
  nlinarith

theorem cutoff_one_support_ball :
    tsupport (KerRealFixedCutoffs934.cutoff 1) ⊆ ball (3/4 : ℝ) := by
  intro q hq
  have h := tsupport_one_sq q hq
  exact ⟨by norm_num, by nlinarith⟩

theorem cutoff_one_plateau_ball (z : SpatialPoint) (hz : z ∈ ball (1/2 : ℝ)) :
    KerRealFixedCutoffs934.cutoff 1 z = 1 := by
  apply (KerRealFixedCutoffs934.fixed_cutoff 1).2.2.2.1
  rw [inner_one, KerRealFixedCutoffs934.radius_le_iff z (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := hz.2
  have : KerRealFixedCutoffs934.radiusSq z = ∑ j : Fin 3, (z j)^2 := rfl
  rw [this]
  linarith

/-- Strict support margin for the second localization: centers in `ball (1/2)` and source points
in the closed `11/16` support satisfy `s(z-q) ≤ 2(s(z)+s(q)) < 185/128 < 4`, hence `r(z-q) < 2`. -/
theorem strict_margin_one (z q : SpatialPoint) (hz : (∑ j : Fin 3, (z j)^2) < 1/4)
    (hq : (∑ j : Fin 3, (q j)^2) ≤ 121/256) :
    KerRealPuncturedKernel933.radius (z - q) < 2 := by
  unfold KerRealPuncturedKernel933.radius KerRealPuncturedKernel933.radiusSq
  rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)]
  simp only [Fin.sum_univ_three, Pi.sub_apply] at hz hq ⊢
  nlinarith [sq_nonneg (z 0 + q 0), sq_nonneg (z 1 + q 1), sq_nonneg (z 2 + q 2)]

/-- Pointwise domination of the second-localization vector integrand by the scalar Holder integrand,
for every source point `q`, at an arbitrary center `z ∈ ball (1/2)`. -/
theorem integrand_domination_one (F : SpatialPoint → Four908) (z : SpatialPoint)
    (hz : z ∈ ball (1/2 : ℝ)) (q : SpatialPoint) :
    ‖KerRealPuncturedKernel933.kernel (z - q)
        (KerRealE1SymbolBridge924.principal
          (localized (KerRealFixedCutoffs934.cutoff 1) F) q)‖ ≤
      KerRealTruncatedKernelMoments934.kernel (z - q) *
        ‖source (KerRealFixedCutoffs934.cutoff 1) F q‖ := by
  change ‖KerRealPuncturedKernel933.kernel (z - q)
      (source (KerRealFixedCutoffs934.cutoff 1) F q)‖ ≤ _
  by_cases h0 : source (KerRealFixedCutoffs934.cutoff 1) F q = 0
  · rw [h0, map_zero, norm_zero, mul_zero]
  · have hq : q ∈ tsupport (KerRealFixedCutoffs934.cutoff 1) :=
      source_support _ F (subset_tsupport _ h0)
    have hzs : (∑ j : Fin 3, (z j)^2) < 1/4 := by
      have := hz.2
      norm_num at this ⊢
      linarith
    rw [← KerRealFirstLocalizationL4931.majorant_eq_kernel]
    exact KerRealPuncturedKernel933.kernel_domination (z - q)
      (strict_margin_one z q hzs (tsupport_one_sq q hq)) _

/-- Explicit-constant local-system pointwise estimate for any nonnegative upper bound `M2` on
`gradientLength 1`, before eliminating the existential witness of `gradient_maximum 1`. -/
theorem local_system_bound_with_M2 (M2 : ℝ) (hM20 : 0 ≤ M2)
    (hM2le : ∀ z : SpatialPoint, KerRealFixedCutoffs934.gradientLength 1 z ≤ M2) :
    0 < KerRealTruncatedKernelMoments934.fixedD ^ 2 *
          max 1 KerRealFirstLocalizationL4931.fixedM1 * max 1 M2 ∧
    ∀ (F : SpatialPoint → Four908)
      (V : SpatialPoint → Four908 →L[ℝ] Four908) (K : ℝ),
      0 ≤ K → ContDiffOn ℝ (∞ : WithTop ℕ∞) F (ball908 0 1) →
      AEStronglyMeasurable V (volume.restrict (ball908 0 1)) →
      IntegrableOn (fun z => ‖F z‖^2) (ball908 0 1) volume →
      (∀ z ∈ ball908 0 1, ‖V z‖ ≤ K) →
      (∀ z ∈ ball908 0 1, principal908 F z + V z (F z) = 0) →
      ∀ z ∈ ball908 0 (1/2),
        ‖F z‖ ≤ (KerRealTruncatedKernelMoments934.fixedD ^ 2 *
          max 1 KerRealFirstLocalizationL4931.fixedM1 * max 1 M2) *
          (1+K)^2 * Real.sqrt (∫ q in ball908 0 1, ‖F q‖^2) := by
  have hDpos : 0 < KerRealTruncatedKernelMoments934.fixedD :=
    KerRealTruncatedKernelMoments934.fixedD_pos_and_bound.1
  have hm1pos : 0 < max 1 KerRealFirstLocalizationL4931.fixedM1 :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hm2pos : 0 < max 1 M2 :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨mul_pos (mul_pos (pow_pos hDpos 2) hm1pos) hm2pos, ?_⟩
  intro F V K hK hF hV hF2 hVnorm hsystem z hz
  rw [ball908_zero] at hF hV hF2 hz ⊢
  have hVnorm' : ∀ q ∈ ball 1, ‖V q‖ ≤ K := by
    intro q hq
    exact hVnorm q (by rwa [ball908_zero])
  have hsystem' : ∀ q ∈ ball 1, KerRealE1SymbolBridge924.principal F q + (V q) (F q) = 0 := by
    intro q hq
    exact hsystem q (by rwa [ball908_zero])
  obtain ⟨hF4, hY1⟩ :=
    KerRealFirstLocalizationL4931.first_localization_l4 F V K hK hF hV hF2 hVnorm' hsystem'
  set chi2 := KerRealFixedCutoffs934.cutoff 1
  have hc2 := KerRealFixedCutoffs934.fixed_cutoff 1
  have hgrad2 : ∀ q : SpatialPoint,
      Real.sqrt (∑ j : Fin 3, (KerRealE1SymbolBridge924.coordDeriv chi2 q j)^2) ≤ M2 :=
    fun q => (gradient_one_eq q) ▸ hM2le q
  have hsys : ∀ q ∈ ball 1, ‖V q‖ ≤ K ∧
      KerRealE1SymbolBridge924.principal F q + (V q) (F q) = 0 :=
    fun q hq => ⟨hVnorm' q hq, hsystem' q hq⟩
  obtain ⟨hG2s, hG2c, hsrc2_smooth, -, -, -⟩ :=
    supplied_cutoff_source (3/4 : ℝ) (Or.inr rfl) chi2 M2 hM20 hc2.1 hc2.2.1 hc2.2.2.1
      cutoff_one_support_ball hgrad2 F V K hK hF hV hF2 hsys
  obtain ⟨hsrc4_int, hsrc4_bound⟩ :=
    KerRealLocalizedSourceNorm949.source_norm_bounds (3/4 : ℝ) (Or.inr rfl) chi2 M2 hM20
      hc2.1 hc2.2.1 hc2.2.2.1 cutoff_one_support_ball hgrad2 F V K hK hF hV hF2 hsys
      4 (Or.inr rfl) hF4
  set h : SpatialPoint → ℝ := fun q => ‖source chi2 F q‖
  have hhmeas : AEStronglyMeasurable h (volume : Measure SpatialPoint) :=
    hsrc2_smooth.continuous.norm.aestronglyMeasurable
  obtain ⟨hH_int, hH_le1, hH_le2⟩ :=
    KerRealAllPointHolder938.all_point_holder h hhmeas (fun _ => norm_nonneg _) hsrc4_int z
  obtain ⟨hvec_int, hrep_eq⟩ :=
    KerRealCompactSmoothRightRepresentation971.compact_smooth_right_representation940
      (localized chi2 F) hG2s hG2c z
  have hG2z : localized chi2 F z = F z := by
    show KerRealFixedCutoffs934.cutoff 1 z • F z = F z
    rw [cutoff_one_plateau_ball z hz, one_smul]
  have hpt : ‖F z‖ ≤ ∫ q : SpatialPoint, KerRealTruncatedKernelMoments934.kernel (z - q) * h q := by
    rw [← hG2z, ← hrep_eq]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hvec_int.norm hH_int (integrand_domination_one F z hz))
  have habs_h : (∫ q : SpatialPoint, |h q|^4) = ∫ q : SpatialPoint, ‖source chi2 F q‖^4 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    change |‖source chi2 F q‖|^4 = ‖source chi2 F q‖^4
    rw [abs_of_nonneg (norm_nonneg _)]
  have hexp4 : (1 : ℝ) / ((4 : ℕ) : ℝ) = 1/4 := by norm_num
  rw [hexp4] at hsrc4_bound
  have hH_bound : (∫ q : SpatialPoint, KerRealTruncatedKernelMoments934.kernel (z - q) * h q) ≤
      KerRealTruncatedKernelMoments934.fixedD *
        (∫ q : SpatialPoint, ‖source chi2 F q‖^4) ^ (1/4 : ℝ) := by
    have := hH_le1.trans hH_le2
    rwa [habs_h] at this
  have hI4_nonneg : 0 ≤ (∫ q in ball (3/4 : ℝ), ‖F q‖^4 ∂volume) ^ (1/4 : ℝ) :=
    Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have habs2 : M2 + K ≤ max 1 M2 * (1 + K) :=
    KerRealFirstLocalizationL4931.absorption M2 K hK
  have h1K : 0 ≤ 1 + K := by linarith
  have hD0 : 0 ≤ KerRealTruncatedKernelMoments934.fixedD := hDpos.le
  have hm10 : 0 ≤ max 1 KerRealFirstLocalizationL4931.fixedM1 := hm1pos.le
  have hm20 : 0 ≤ max 1 M2 := hm2pos.le
  calc ‖F z‖
      ≤ ∫ q : SpatialPoint, KerRealTruncatedKernelMoments934.kernel (z - q) * h q := hpt
    _ ≤ KerRealTruncatedKernelMoments934.fixedD *
          (∫ q : SpatialPoint, ‖source chi2 F q‖^4) ^ (1/4 : ℝ) := hH_bound
    _ ≤ KerRealTruncatedKernelMoments934.fixedD *
          ((M2 + K) * (∫ q in ball (3/4 : ℝ), ‖F q‖^4 ∂volume) ^ (1/4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsrc4_bound hD0
    _ ≤ KerRealTruncatedKernelMoments934.fixedD *
          (max 1 M2 * (1 + K) * (∫ q in ball (3/4 : ℝ), ‖F q‖^4 ∂volume) ^ (1/4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right habs2 hI4_nonneg) hD0
    _ ≤ KerRealTruncatedKernelMoments934.fixedD *
          (max 1 M2 * (1 + K) *
            (KerRealTruncatedKernelMoments934.fixedD *
              max 1 KerRealFirstLocalizationL4931.fixedM1 * (1 + K) *
              Real.sqrt (∫ q in ball 1, ‖F q‖^2 ∂volume))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hY1 (mul_nonneg hm20 h1K)) hD0
    _ = (KerRealTruncatedKernelMoments934.fixedD ^ 2 *
          max 1 KerRealFirstLocalizationL4931.fixedM1 * max 1 M2) *
          (1+K)^2 * Real.sqrt (∫ q in ball 1, ‖F q‖^2) := by ring

theorem local_system_bound908 :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : SpatialPoint → Four908)
      (V : SpatialPoint → Four908 →L[ℝ] Four908) (K : ℝ),
      0 ≤ K → ContDiffOn ℝ (∞ : WithTop ℕ∞) F (ball908 0 1) →
      AEStronglyMeasurable V (volume.restrict (ball908 0 1)) →
      IntegrableOn (fun z => ‖F z‖^2) (ball908 0 1) volume →
      (∀ z ∈ ball908 0 1, ‖V z‖ ≤ K) →
      (∀ z ∈ ball908 0 1, principal908 F z + V z (F z) = 0) →
      ∀ z ∈ ball908 0 (1/2),
        ‖F z‖ ≤ C*(1+K)^2 * Real.sqrt (∫ q in ball908 0 1, ‖F q‖^2) := by
  obtain ⟨M2, hM20, hM2le, -⟩ := KerRealFixedCutoffs934.gradient_maximum 1
  exact ⟨_, local_system_bound_with_M2 M2 hM20 hM2le⟩

end KerRealLocalSystem974

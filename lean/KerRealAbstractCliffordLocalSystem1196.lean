import KerRealAbstractCliffordFirstLocalization1192
import KerRealLocalSystem974
/-! # R1 leaves L9 and L10: local-system pointwise bound at an abstract left-Clifford symbol
(job kerreal-r1localsys9-1196-e7b818)

Transcription of the accepted 974 proof `KerRealLocalSystem974.local_system_bound_with_M2`
(work/parallel-kw/kerreal-j0lean-976-996118/src/KerRealLocalSystem974.lean:100-200) and of
`local_system_bound908` (:202-214) from the 924 symbol at `E = En 4` to `principalA α` at every `n`, `m` and
every `α` with the LEFT Clifford relation:
* 931 `first_localization_l4` ↦ accepted L8 `firstLocalizationA_l4_1192`;
* 935 `supplied_cutoff_source` ↦ accepted L6 `suppliedCutoffSourceA1184` (same binders, R = 3/4);
* 949 `source_norm_bounds` ↦ accepted L7 `sourceA_norm_bounds1187` (same binders, R = 3/4, p = 4);
* 971 `compact_smooth_right_representation940` ↦ accepted L5 `kernelA_right_representation1186`;
* 974 `integrand_domination_one` (via 933 `kernel_domination`, which uses the right relation) ↦
  `integrandDominationOneA1196` below, routed through accepted L2 `kernelA_domination1180` (left relation only)
  on the original strict support (974 `strict_margin_one`, `tsupport_one_sq`), exactly as L8 re-routed 931;
* the alpha-free 974 helpers (`ball908_zero`, `gradient_one_eq`, `cutoff_one_support_ball`,
  `cutoff_one_plateau_ball`), 934 cutoffs/moments, 931 `majorant_eq_kernel`/`absorption`, and 938
  `all_point_holder` are reused unchanged.
This module does not import the sorry-bearing 1175 skeleton. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff Topology

namespace KerRealAbstractCliffordLocalSystem1196

open KerRealAbstractCliffordCutoffSource1184 (Z En)
open KerRealAbstractCliffordAlgebra1178 (CliffordRel kernelA)
open KerRealAbstractCliffordDerivative1178 (principalA localizedA sourceA)

/-- 974 `integrand_domination_one` at `principalA α`, re-routed through accepted L2 `kernelA_domination1180`:
pointwise domination of the second-localization vector integrand by the scalar Holder integrand, for every source
point `q`, at a center `z ∈ ball (1/2)`. -/
theorem integrandDominationOneA1196 {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m)) (hα : CliffordRel α)
    (F : Z → En n) (z : Z) (hz : z ∈ KerRealSuppliedCutoffSource935.ball (1/2 : ℝ)) (q : Z) :
    ‖kernelA α (z - q) (principalA α (localizedA (KerRealFixedCutoffs934.cutoff 1) F) q)‖ ≤
      KerRealTruncatedKernelMoments934.kernel (z - q) *
        ‖sourceA α (KerRealFixedCutoffs934.cutoff 1) F q‖ := by
  change ‖kernelA α (z - q) (sourceA α (KerRealFixedCutoffs934.cutoff 1) F q)‖ ≤ _
  by_cases h0 : sourceA α (KerRealFixedCutoffs934.cutoff 1) F q = 0
  · rw [h0, map_zero, norm_zero, norm_zero, mul_zero]
  · have hq : q ∈ tsupport (KerRealFixedCutoffs934.cutoff 1) :=
      KerRealAbstractCliffordCutoffSource1184.sourceA_support1184 α _ F (subset_tsupport _ h0)
    have hzs : (∑ j : Fin 3, (z j)^2) < 1/4 := by
      have := hz.2
      norm_num at this ⊢
      linarith
    rw [← KerRealFirstLocalizationL4931.majorant_eq_kernel]
    exact KerRealAbstractCliffordKernelDomination1180.kernelA_domination1180 α hα (z - q)
      (KerRealLocalSystem974.strict_margin_one z q hzs (KerRealLocalSystem974.tsupport_one_sq q hq)) _

/-- The abstract interior bound: the 1175 skeleton definition `LocalSystemBoundA`
(KerRealR1AbstractClifford1175.lean:64-72) restated verbatim under a new name. -/
def LocalSystemBoundA1196 {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : Z → En n) (V : Z → En n →L[ℝ] En m) (K : ℝ),
    0 ≤ K → ContDiffOn ℝ (∞ : WithTop ℕ∞) F (KerRealLocalSystem974.ball908 0 1) →
    AEStronglyMeasurable V (volume.restrict (KerRealLocalSystem974.ball908 0 1)) →
    IntegrableOn (fun z => ‖F z‖^2) (KerRealLocalSystem974.ball908 0 1) volume →
    (∀ z ∈ KerRealLocalSystem974.ball908 0 1, ‖V z‖ ≤ K) →
    (∀ z ∈ KerRealLocalSystem974.ball908 0 1, principalA α F z + V z (F z) = 0) →
    ∀ z ∈ KerRealLocalSystem974.ball908 0 (1/2),
      ‖F z‖ ≤ C * (1+K)^2 * Real.sqrt (∫ q in KerRealLocalSystem974.ball908 0 1, ‖F q‖^2)

variable {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m))

/-- R1 leaf L9 (1175 skeleton `local_system_bound_with_M2`, KerRealR1AbstractClifford1175.lean:214-227, same
binders and conclusion; the skeleton's section variable `α` is explicit). -/
theorem localSystemBoundA_with_M2_1196 (hα : CliffordRel α) (M2 : ℝ) (hM20 : 0 ≤ M2)
    (hM2le : ∀ z : Z, KerRealFixedCutoffs934.gradientLength 1 z ≤ M2) :
    0 < KerRealTruncatedKernelMoments934.fixedD ^ 2 *
          max 1 KerRealFirstLocalizationL4931.fixedM1 * max 1 M2 ∧
    ∀ (F : Z → En n) (V : Z → En n →L[ℝ] En m) (K : ℝ),
      0 ≤ K → ContDiffOn ℝ (∞ : WithTop ℕ∞) F (KerRealLocalSystem974.ball908 0 1) →
      AEStronglyMeasurable V (volume.restrict (KerRealLocalSystem974.ball908 0 1)) →
      IntegrableOn (fun z => ‖F z‖^2) (KerRealLocalSystem974.ball908 0 1) volume →
      (∀ z ∈ KerRealLocalSystem974.ball908 0 1, ‖V z‖ ≤ K) →
      (∀ z ∈ KerRealLocalSystem974.ball908 0 1, principalA α F z + V z (F z) = 0) →
      ∀ z ∈ KerRealLocalSystem974.ball908 0 (1/2),
        ‖F z‖ ≤ (KerRealTruncatedKernelMoments934.fixedD ^ 2 *
          max 1 KerRealFirstLocalizationL4931.fixedM1 * max 1 M2) *
          (1+K)^2 * Real.sqrt (∫ q in KerRealLocalSystem974.ball908 0 1, ‖F q‖^2) := by
  have hDpos : 0 < KerRealTruncatedKernelMoments934.fixedD :=
    KerRealTruncatedKernelMoments934.fixedD_pos_and_bound.1
  have hm1pos : 0 < max 1 KerRealFirstLocalizationL4931.fixedM1 :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hm2pos : 0 < max 1 M2 :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨mul_pos (mul_pos (pow_pos hDpos 2) hm1pos) hm2pos, ?_⟩
  intro F V K hK hF hV hF2 hVnorm hsystem z hz
  rw [KerRealLocalSystem974.ball908_zero] at hF hV hF2 hz ⊢
  have hVnorm' : ∀ q ∈ KerRealSuppliedCutoffSource935.ball 1, ‖V q‖ ≤ K := by
    intro q hq
    exact hVnorm q (by rwa [KerRealLocalSystem974.ball908_zero])
  have hsystem' : ∀ q ∈ KerRealSuppliedCutoffSource935.ball 1, principalA α F q + (V q) (F q) = 0 := by
    intro q hq
    exact hsystem q (by rwa [KerRealLocalSystem974.ball908_zero])
  obtain ⟨hF4, hY1⟩ :=
    KerRealAbstractCliffordFirstLocalization1192.firstLocalizationA_l4_1192 α hα F V K hK hF hV hF2
      hVnorm' hsystem'
  set chi2 := KerRealFixedCutoffs934.cutoff 1
  have hc2 := KerRealFixedCutoffs934.fixed_cutoff 1
  have hgrad2 : ∀ q : Z,
      Real.sqrt (∑ j : Fin 3, (KerRealE1SymbolBridge924.coordDeriv chi2 q j)^2) ≤ M2 :=
    fun q => (KerRealLocalSystem974.gradient_one_eq q) ▸ hM2le q
  have hsys : ∀ q ∈ KerRealSuppliedCutoffSource935.ball 1, ‖V q‖ ≤ K ∧
      principalA α F q + (V q) (F q) = 0 :=
    fun q hq => ⟨hVnorm' q hq, hsystem' q hq⟩
  obtain ⟨hG2s, hG2c, hsrc2_smooth, -, -, -⟩ :=
    KerRealAbstractCliffordCutoffSource1184.suppliedCutoffSourceA1184 α hα (3/4 : ℝ) (Or.inr rfl) chi2 M2
      hM20 hc2.1 hc2.2.1 hc2.2.2.1 KerRealLocalSystem974.cutoff_one_support_ball hgrad2 F V K hK hF hV hF2
      hsys
  obtain ⟨hsrc4_int, hsrc4_bound⟩ :=
    KerRealAbstractCliffordSourceNormBounds1187.sourceA_norm_bounds1187 α hα (3/4 : ℝ) (Or.inr rfl) chi2 M2
      hM20 hc2.1 hc2.2.1 hc2.2.2.1 KerRealLocalSystem974.cutoff_one_support_ball hgrad2 F V K hK hF hV hF2
      hsys 4 (Or.inr rfl) hF4
  set h : Z → ℝ := fun q => ‖sourceA α chi2 F q‖
  have hhmeas : AEStronglyMeasurable h (volume : Measure Z) :=
    hsrc2_smooth.continuous.norm.aestronglyMeasurable
  obtain ⟨hH_int, hH_le1, hH_le2⟩ :=
    KerRealAllPointHolder938.all_point_holder h hhmeas (fun _ => norm_nonneg _) hsrc4_int z
  obtain ⟨hvec_int, hrep_eq⟩ :=
    KerRealAbstractCliffordRightRepresentation1186.kernelA_right_representation1186 α hα
      (localizedA chi2 F) hG2s hG2c z
  have hG2z : localizedA chi2 F z = F z := by
    show KerRealFixedCutoffs934.cutoff 1 z • F z = F z
    rw [KerRealLocalSystem974.cutoff_one_plateau_ball z hz, one_smul]
  have hpt : ‖F z‖ ≤ ∫ q : Z, KerRealTruncatedKernelMoments934.kernel (z - q) * h q := by
    rw [← hG2z, ← hrep_eq]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hvec_int.norm hH_int (integrandDominationOneA1196 α hα F z hz))
  have habs_h : (∫ q : Z, |h q|^4) = ∫ q : Z, ‖sourceA α chi2 F q‖^4 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    change |‖sourceA α chi2 F q‖|^4 = ‖sourceA α chi2 F q‖^4
    rw [abs_of_nonneg (norm_nonneg _)]
  have hexp4 : (1 : ℝ) / ((4 : ℕ) : ℝ) = 1/4 := by norm_num
  rw [hexp4] at hsrc4_bound
  have hH_bound : (∫ q : Z, KerRealTruncatedKernelMoments934.kernel (z - q) * h q) ≤
      KerRealTruncatedKernelMoments934.fixedD *
        (∫ q : Z, ‖sourceA α chi2 F q‖^4) ^ (1/4 : ℝ) := by
    have := hH_le1.trans hH_le2
    rwa [habs_h] at this
  have hI4_nonneg :
      0 ≤ (∫ q in KerRealSuppliedCutoffSource935.ball (3/4 : ℝ), ‖F q‖^4 ∂volume) ^ (1/4 : ℝ) :=
    Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have habs2 : M2 + K ≤ max 1 M2 * (1 + K) :=
    KerRealFirstLocalizationL4931.absorption M2 K hK
  have h1K : 0 ≤ 1 + K := by linarith
  have hD0 : 0 ≤ KerRealTruncatedKernelMoments934.fixedD := hDpos.le
  have hm20 : 0 ≤ max 1 M2 := hm2pos.le
  calc ‖F z‖
      ≤ ∫ q : Z, KerRealTruncatedKernelMoments934.kernel (z - q) * h q := hpt
    _ ≤ KerRealTruncatedKernelMoments934.fixedD *
          (∫ q : Z, ‖sourceA α chi2 F q‖^4) ^ (1/4 : ℝ) := hH_bound
    _ ≤ KerRealTruncatedKernelMoments934.fixedD *
          ((M2 + K) *
            (∫ q in KerRealSuppliedCutoffSource935.ball (3/4 : ℝ), ‖F q‖^4 ∂volume) ^ (1/4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsrc4_bound hD0
    _ ≤ KerRealTruncatedKernelMoments934.fixedD *
          (max 1 M2 * (1 + K) *
            (∫ q in KerRealSuppliedCutoffSource935.ball (3/4 : ℝ), ‖F q‖^4 ∂volume) ^ (1/4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right habs2 hI4_nonneg) hD0
    _ ≤ KerRealTruncatedKernelMoments934.fixedD *
          (max 1 M2 * (1 + K) *
            (KerRealTruncatedKernelMoments934.fixedD *
              max 1 KerRealFirstLocalizationL4931.fixedM1 * (1 + K) *
              Real.sqrt (∫ q in KerRealSuppliedCutoffSource935.ball 1, ‖F q‖^2 ∂volume))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hY1 (mul_nonneg hm20 h1K)) hD0
    _ = (KerRealTruncatedKernelMoments934.fixedD ^ 2 *
          max 1 KerRealFirstLocalizationL4931.fixedM1 * max 1 M2) *
          (1+K)^2 * Real.sqrt (∫ q in KerRealSuppliedCutoffSource935.ball 1, ‖F q‖^2) := by ring

/-- R1 leaf L10 (1175 skeleton `local_system_bound`, KerRealR1AbstractClifford1175.lean:230): the existential
form, with `M2` taken from 934 `gradient_maximum 1`, as 974 `local_system_bound908` does. -/
theorem localSystemBoundA_1196 (hα : CliffordRel α) : LocalSystemBoundA1196 α := by
  obtain ⟨M2, hM20, hM2le, -⟩ := KerRealFixedCutoffs934.gradient_maximum 1
  exact ⟨_, localSystemBoundA_with_M2_1196 α hα M2 hM20 hM2le⟩

end KerRealAbstractCliffordLocalSystem1196

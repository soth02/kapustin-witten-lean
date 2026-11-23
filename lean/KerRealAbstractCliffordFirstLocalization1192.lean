import KerRealAbstractCliffordSourceNormBounds1187
import KerRealAbstractCliffordRightRepresentation1186
import KerRealFirstLocalizationL4931
/-! # R1 leaf L8: first localization L4 bound at an abstract left-Clifford symbol (job kerreal-r1firstloc8-1192-1f81a5)

Transcription of the accepted 931 proof `KerRealFirstLocalizationL4931.first_localization_l4`
(work/parallel-kw/kerreal-y1lean-974-ceaa6a/src/KerRealFirstLocalizationL4931.lean:108-191) from the 924 symbol at
`E = En 4` to `principalA α` at every `n`, `m` and every `α` with the LEFT Clifford relation:
* 935 `supplied_cutoff_source` ↦ accepted L6 `suppliedCutoffSourceA1184` (same binders);
* 949 `source_norm_bounds` ↦ accepted L7 `sourceA_norm_bounds1187` (same binders);
* 971 `compact_smooth_right_representation940` ↦ accepted L5 `kernelA_right_representation1186`;
* 931 `integrand_domination` (via 933 `kernel_domination`, which uses the right relation) ↦
  `integrandDominationA1192` below, routed through accepted L2 `kernelA_domination1180` (left relation only);
* the carrier-free 931 helpers (`fixedM1_spec`, `gradient_eq`, `tsupport_sq`, `cutoff_support_ball`,
  `cutoff_plateau_ball`, `strict_margin`, `majorant_eq_kernel`, `absorption`), 934 cutoffs/moments, 938 Young and
  949 `ball_measurable` are reused unchanged.
This module does not import the sorry-bearing 1175 skeleton. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff Topology

namespace KerRealAbstractCliffordFirstLocalization1192

open KerRealAbstractCliffordCutoffSource1184 (Z En)
open KerRealAbstractCliffordAlgebra1178 (CliffordRel kernelA)
open KerRealAbstractCliffordDerivative1178 (principalA localizedA sourceA)

/-- 931 `integrand_domination` at `principalA α`, re-routed through accepted L2 `kernelA_domination1180`:
pointwise domination of the vector integrand by the scalar Young integrand, for every source point `q`, at a center
`z ∈ ball (3/4)`. -/
theorem integrandDominationA1192 {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m)) (hα : CliffordRel α)
    (F : Z → En n) (z : Z) (hz : z ∈ KerRealSuppliedCutoffSource935.ball (3/4 : ℝ)) (q : Z) :
    ‖kernelA α (z - q) (principalA α (localizedA (KerRealFixedCutoffs934.cutoff 0) F) q)‖ ≤
      KerRealTruncatedKernelMoments934.kernel (z - q) *
        ‖sourceA α (KerRealFixedCutoffs934.cutoff 0) F q‖ := by
  change ‖kernelA α (z - q) (sourceA α (KerRealFixedCutoffs934.cutoff 0) F q)‖ ≤ _
  by_cases h0 : sourceA α (KerRealFixedCutoffs934.cutoff 0) F q = 0
  · rw [h0, map_zero, norm_zero, norm_zero, mul_zero]
  · have hq : q ∈ tsupport (KerRealFixedCutoffs934.cutoff 0) :=
      KerRealAbstractCliffordCutoffSource1184.sourceA_support1184 α _ F (subset_tsupport _ h0)
    have hzs : (∑ j : Fin 3, (z j)^2) < 9/16 := by
      have := hz.2
      norm_num at this ⊢
      linarith
    rw [← KerRealFirstLocalizationL4931.majorant_eq_kernel]
    exact KerRealAbstractCliffordKernelDomination1180.kernelA_domination1180 α hα (z - q)
      (KerRealFirstLocalizationL4931.strict_margin z q hzs
        (KerRealFirstLocalizationL4931.tsupport_sq q hq)) _

variable {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m))

/-- R1 leaf L8 (1175 skeleton `first_localization_l4`, KerRealR1AbstractClifford1175.lean:198-209, same binders and
conclusion; the skeleton's section variable `α` is explicit). -/
theorem firstLocalizationA_l4_1192 (hα : CliffordRel α)
    (F : Z → En n) (V : Z → (En n →L[ℝ] En m)) (K : ℝ)
    (hK : 0 ≤ K)
    (hF : ContDiffOn ℝ ∞ F (KerRealSuppliedCutoffSource935.ball 1))
    (hV : AEStronglyMeasurable V (volume.restrict (KerRealSuppliedCutoffSource935.ball 1)))
    (hF2 : IntegrableOn (fun z => ‖F z‖^2) (KerRealSuppliedCutoffSource935.ball 1) volume)
    (hVnorm : ∀ z ∈ KerRealSuppliedCutoffSource935.ball 1, ‖V z‖ ≤ K)
    (hsystem : ∀ z ∈ KerRealSuppliedCutoffSource935.ball 1, principalA α F z + (V z) (F z) = 0) :
    IntegrableOn (fun z => ‖F z‖^4) (KerRealSuppliedCutoffSource935.ball (3/4 : ℝ)) volume ∧
    (∫ z in KerRealSuppliedCutoffSource935.ball (3/4 : ℝ), ‖F z‖^4 ∂volume) ^ (1/4 : ℝ) ≤
      KerRealTruncatedKernelMoments934.fixedD * max 1 KerRealFirstLocalizationL4931.fixedM1 *
        (1+K) * Real.sqrt (∫ z in KerRealSuppliedCutoffSource935.ball 1, ‖F z‖^2 ∂volume) := by
  obtain ⟨hM0, hMle, -⟩ := KerRealFirstLocalizationL4931.fixedM1_spec
  set chi := KerRealFixedCutoffs934.cutoff 0 with hchi_def
  have hc := KerRealFixedCutoffs934.fixed_cutoff 0
  have hgrad : ∀ z : Z,
      Real.sqrt (∑ j : Fin 3, (KerRealE1SymbolBridge924.coordDeriv chi z j)^2) ≤
        KerRealFirstLocalizationL4931.fixedM1 :=
    fun z => (KerRealFirstLocalizationL4931.gradient_eq z) ▸ hMle z
  have hsys : ∀ z ∈ KerRealSuppliedCutoffSource935.ball 1, ‖V z‖ ≤ K ∧
      principalA α F z + (V z) (F z) = 0 :=
    fun z hz => ⟨hVnorm z hz, hsystem z hz⟩
  obtain ⟨hGs, hGc, hsmooth, -, -, -⟩ :=
    KerRealAbstractCliffordCutoffSource1184.suppliedCutoffSourceA1184 α hα 1 (Or.inl rfl) chi
      KerRealFirstLocalizationL4931.fixedM1 hM0 hc.1 hc.2.1 hc.2.2.1
      KerRealFirstLocalizationL4931.cutoff_support_ball hgrad F V K hK hF hV hF2 hsys
  obtain ⟨hsrc2, hsrcb⟩ :=
    KerRealAbstractCliffordSourceNormBounds1187.sourceA_norm_bounds1187 α hα 1 (Or.inl rfl) chi
      KerRealFirstLocalizationL4931.fixedM1 hM0 hc.1 hc.2.1 hc.2.2.1
      KerRealFirstLocalizationL4931.cutoff_support_ball hgrad F V K hK hF hV hF2 hsys 2 (Or.inl rfl) hF2
  set h : Z → ℝ := fun q => ‖sourceA α chi F q‖ with hh_def
  have hhmeas : AEStronglyMeasurable h (volume : Measure Z) :=
    hsmooth.continuous.norm.aestronglyMeasurable
  obtain ⟨hY1, -, hY3, hY4, hY5⟩ :=
    KerRealFixedKernelYoung938.fixed_kernel_young h hhmeas (fun q => norm_nonneg _) hsrc2
  -- Pointwise bound on the good centers of `ball (3/4)`.
  have hpt : ∀ᵐ z ∂(volume.restrict (KerRealSuppliedCutoffSource935.ball (3/4 : ℝ))),
      ‖F z‖^4 ≤ |∫ q : Z, KerRealTruncatedKernelMoments934.kernel (z-q) * h q|^4 := by
    rw [ae_restrict_iff' (KerRealLocalizedSourceNorm949.ball_measurable _)]
    filter_upwards [hY1] with z hint hz
    have hrep := KerRealAbstractCliffordRightRepresentation1186.kernelA_right_representation1186 α hα
      (localizedA chi F) hGs hGc z
    have hGz : localizedA chi F z = F z := by
      show KerRealFixedCutoffs934.cutoff 0 z • F z = F z
      rw [KerRealFirstLocalizationL4931.cutoff_plateau_ball z hz, one_smul]
    have hle : ‖F z‖ ≤ ∫ q : Z, KerRealTruncatedKernelMoments934.kernel (z-q) * h q := by
      rw [← hGz, ← hrep.2]
      exact norm_integral_le_of_norm_le hint (ae_of_all _ (integrandDominationA1192 α hα F z hz))
    have habs : ‖F z‖ ≤ |∫ q : Z, KerRealTruncatedKernelMoments934.kernel (z-q) * h q| :=
      hle.trans (le_abs_self _)
    exact pow_le_pow_left₀ (norm_nonneg _) habs 4
  have hB34 : KerRealSuppliedCutoffSource935.ball (3/4 : ℝ) ⊆ KerRealSuppliedCutoffSource935.ball 1 :=
    KerRealSuppliedCutoffSource935.ball_subset _ (Or.inr rfl)
  have hFmeas : AEStronglyMeasurable (fun z => ‖F z‖^4)
      (volume.restrict (KerRealSuppliedCutoffSource935.ball (3/4 : ℝ))) :=
    ((hF.continuousOn.mono hB34).norm.pow 4).aestronglyMeasurable
      (KerRealLocalizedSourceNorm949.ball_measurable _)
  have hint4 : IntegrableOn (fun z => ‖F z‖^4) (KerRealSuppliedCutoffSource935.ball (3/4 : ℝ)) volume := by
    refine Integrable.mono' hY3.integrableOn hFmeas ?_
    filter_upwards [hpt] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact hz
  refine ⟨hint4, ?_⟩
  have hI1 : (∫ z in KerRealSuppliedCutoffSource935.ball (3/4 : ℝ), ‖F z‖^4 ∂volume) ≤
      ∫ z, |∫ q : Z, KerRealTruncatedKernelMoments934.kernel (z-q) * h q|^4 := by
    refine (setIntegral_mono_ae_restrict hint4 hY3.integrableOn hpt).trans ?_
    exact setIntegral_le_integral hY3 (ae_of_all _ (fun z => by positivity))
  have hroot := Real.rpow_le_rpow
    (setIntegral_nonneg (KerRealLocalizedSourceNorm949.ball_measurable _)
      (fun z _ => by positivity)) hI1 (by norm_num : (0:ℝ) ≤ 1/4)
  have hexp : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1/2 := by norm_num
  rw [hexp, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hsrcb
  have hD := KerRealTruncatedKernelMoments934.fixedD_pos_and_bound.1.le
  have hsq : Real.sqrt (∫ q : Z, (h q)^2) ≤
      (KerRealFirstLocalizationL4931.fixedM1 + K) *
        Real.sqrt (∫ z in KerRealSuppliedCutoffSource935.ball 1, ‖F z‖^2 ∂volume) := hsrcb
  calc (∫ z in KerRealSuppliedCutoffSource935.ball (3/4 : ℝ), ‖F z‖^4 ∂volume) ^ (1/4 : ℝ)
      ≤ (∫ z, |∫ q : Z, KerRealTruncatedKernelMoments934.kernel (z-q) * h q|^4) ^ (1/4 : ℝ) :=
        hroot
    _ ≤ KerRealTruncatedKernelMoments934.fixedD * Real.sqrt (∫ q : Z, (h q)^2) := hY4.trans hY5
    _ ≤ KerRealTruncatedKernelMoments934.fixedD *
          ((KerRealFirstLocalizationL4931.fixedM1 + K) *
            Real.sqrt (∫ z in KerRealSuppliedCutoffSource935.ball 1, ‖F z‖^2 ∂volume)) :=
        mul_le_mul_of_nonneg_left hsq hD
    _ ≤ KerRealTruncatedKernelMoments934.fixedD * max 1 KerRealFirstLocalizationL4931.fixedM1 * (1+K) *
          Real.sqrt (∫ z in KerRealSuppliedCutoffSource935.ball 1, ‖F z‖^2 ∂volume) := by
        rw [mul_assoc (KerRealTruncatedKernelMoments934.fixedD * max 1 KerRealFirstLocalizationL4931.fixedM1),
          mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hD
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (KerRealFirstLocalizationL4931.absorption KerRealFirstLocalizationL4931.fixedM1 K hK)
          (Real.sqrt_nonneg _)

end KerRealAbstractCliffordFirstLocalization1192

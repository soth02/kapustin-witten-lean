import KerRealCompactSmoothRightRepresentation971
import KerRealLocalizedSourceNorm949
import KerRealFixedKernelYoung938
import KerRealFixedCutoffs934
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff Topology
namespace KerRealFirstLocalizationL4931
open KerRealSuppliedCutoffSource935

-- The unique actual maximum, fixed before F,V,K; no new witness/choice premise.
noncomputable def fixedM1 : ℝ :=
  sSup (Set.range (KerRealFixedCutoffs934.gradientLength 0))

/-- `fixedM1` is accepted934's attained maximum of the actual gradient length of `cutoff 0`. -/
theorem fixedM1_spec :
    0 ≤ fixedM1 ∧ (∀ z : Z, KerRealFixedCutoffs934.gradientLength 0 z ≤ fixedM1) ∧
      ∃ z0 : Z, KerRealFixedCutoffs934.radius z0 ≤ KerRealFixedCutoffs934.outerRadius 0 ∧
        KerRealFixedCutoffs934.gradientLength 0 z0 = fixedM1 := by
  obtain ⟨M, hM0, hMle, z0, hz0r, hz0⟩ := KerRealFixedCutoffs934.gradient_maximum 0
  have hG : IsGreatest (Set.range (KerRealFixedCutoffs934.gradientLength 0)) M :=
    ⟨⟨z0, hz0⟩, by rintro _ ⟨z, rfl⟩; exact hMle z⟩
  have hEq : fixedM1 = M := hG.csSup_eq
  rw [hEq]
  exact ⟨hM0, hMle, z0, hz0r, hz0⟩

/-- Accepted933's truncated majorant is literally accepted934's scalar kernel. -/
theorem majorant_eq_kernel (t : Z) :
    KerRealPuncturedKernel933.truncatedMajorant t = KerRealTruncatedKernelMoments934.kernel t :=
  rfl

/-- The 934 gradient length is the 924 coordinate-derivative gradient used by 935/949. -/
theorem gradient_eq (z : Z) :
    KerRealFixedCutoffs934.gradientLength 0 z =
      Real.sqrt (∑ j : Fin 3,
        (KerRealE1SymbolBridge924.coordDeriv (KerRealFixedCutoffs934.cutoff 0) z j)^2) :=
  rfl

theorem outer_zero : KerRealFixedCutoffs934.outerRadius 0 = 7/8 := by
  simp [KerRealFixedCutoffs934.outerRadius]

theorem inner_zero : KerRealFixedCutoffs934.innerRadius 0 = 3/4 := by
  simp [KerRealFixedCutoffs934.innerRadius]

/-- Closed support face of `cutoff 0`, as a coordinate square-sum bound. -/
theorem tsupport_sq (q : Z) (hq : q ∈ tsupport (KerRealFixedCutoffs934.cutoff 0)) :
    (∑ j : Fin 3, (q j)^2) ≤ 49/64 := by
  rw [(KerRealFixedCutoffs934.fixed_cutoff 0).2.2.2.2.1] at hq
  have hq' : KerRealFixedCutoffs934.radius q ≤ 7/8 := by
    have := hq
    simp only [Set.mem_setOf_eq, outer_zero] at this
    exact this
  have h := (KerRealFixedCutoffs934.radius_le_iff q (by norm_num : (0:ℝ) ≤ 7/8)).1 hq'
  have : KerRealFixedCutoffs934.radiusSq q = ∑ j : Fin 3, (q j)^2 := rfl
  rw [this] at h
  nlinarith

theorem cutoff_support_ball : tsupport (KerRealFixedCutoffs934.cutoff 0) ⊆ ball 1 := by
  intro q hq
  have h := tsupport_sq q hq
  exact ⟨by norm_num, by nlinarith⟩

theorem cutoff_plateau_ball (z : Z) (hz : z ∈ ball (3/4 : ℝ)) :
    KerRealFixedCutoffs934.cutoff 0 z = 1 := by
  apply (KerRealFixedCutoffs934.fixed_cutoff 0).2.2.2.1
  rw [inner_zero, KerRealFixedCutoffs934.radius_le_iff z (by norm_num : (0:ℝ) ≤ 3/4)]
  have h := hz.2
  have : KerRealFixedCutoffs934.radiusSq z = ∑ j : Fin 3, (z j)^2 := rfl
  rw [this]
  linarith

/-- The strict support margin: centers in `ball (3/4)` and source points in the closed
`7/8` support stay strictly inside accepted933's domination radius `2`. -/
theorem strict_margin (z q : Z) (hz : (∑ j : Fin 3, (z j)^2) < 9/16)
    (hq : (∑ j : Fin 3, (q j)^2) ≤ 49/64) :
    KerRealPuncturedKernel933.radius (z - q) < 2 := by
  unfold KerRealPuncturedKernel933.radius KerRealPuncturedKernel933.radiusSq
  rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)]
  simp only [Fin.sum_univ_three, Pi.sub_apply] at hz hq ⊢
  nlinarith [sq_nonneg (z 0 + q 0), sq_nonneg (z 1 + q 1), sq_nonneg (z 2 + q 2)]

/-- Pointwise domination of the vector integrand by the scalar Young integrand,
for every source point `q`, at a center `z ∈ ball (3/4)`. -/
theorem integrand_domination (F : Z → E) (z : Z) (hz : z ∈ ball (3/4 : ℝ)) (q : Z) :
    ‖KerRealPuncturedKernel933.kernel (z - q)
        (KerRealE1SymbolBridge924.principal
          (localized (KerRealFixedCutoffs934.cutoff 0) F) q)‖ ≤
      KerRealTruncatedKernelMoments934.kernel (z - q) *
        ‖source (KerRealFixedCutoffs934.cutoff 0) F q‖ := by
  change ‖KerRealPuncturedKernel933.kernel (z - q)
      (source (KerRealFixedCutoffs934.cutoff 0) F q)‖ ≤ _
  by_cases h0 : source (KerRealFixedCutoffs934.cutoff 0) F q = 0
  · rw [h0, map_zero, norm_zero, mul_zero]
  · have hq : q ∈ tsupport (KerRealFixedCutoffs934.cutoff 0) :=
      source_support _ F (subset_tsupport _ h0)
    have hzs : (∑ j : Fin 3, (z j)^2) < 9/16 := by
      have := hz.2
      norm_num at this ⊢
      linarith
    rw [← majorant_eq_kernel]
    exact KerRealPuncturedKernel933.kernel_domination (z - q)
      (strict_margin z q hzs (tsupport_sq q hq)) _

theorem absorption (M K : ℝ) (hK : 0 ≤ K) : M + K ≤ max 1 M * (1 + K) := by
  nlinarith [le_max_left 1 M, le_max_right 1 M]

theorem first_localization_l4
    (F : Z → E) (V : Z → (E →L[ℝ] E)) (K : ℝ)
    (hK : 0 ≤ K)
    (hF : ContDiffOn ℝ ∞ F (ball 1))
    (hV : AEStronglyMeasurable V (volume.restrict (ball 1)))
    (hF2 : IntegrableOn (fun z => ‖F z‖^2) (ball 1) volume)
    (hVnorm : ∀ z ∈ ball 1, ‖V z‖ ≤ K)
    (hsystem : ∀ z ∈ ball 1,
      KerRealE1SymbolBridge924.principal F z + (V z) (F z) = 0) :
    IntegrableOn (fun z => ‖F z‖^4) (ball (3/4 : ℝ)) volume ∧
    (∫ z in ball (3/4 : ℝ), ‖F z‖^4 ∂volume) ^ (1/4 : ℝ) ≤
      KerRealTruncatedKernelMoments934.fixedD * max 1 fixedM1 * (1+K) *
        Real.sqrt (∫ z in ball 1, ‖F z‖^2 ∂volume) := by
  obtain ⟨hM0, hMle, -⟩ := fixedM1_spec
  set chi := KerRealFixedCutoffs934.cutoff 0 with hchi_def
  have hc := KerRealFixedCutoffs934.fixed_cutoff 0
  have hgrad : ∀ z : Z,
      Real.sqrt (∑ j : Fin 3, (KerRealE1SymbolBridge924.coordDeriv chi z j)^2) ≤ fixedM1 :=
    fun z => (gradient_eq z) ▸ hMle z
  have hsys : ∀ z ∈ ball 1, ‖V z‖ ≤ K ∧
      KerRealE1SymbolBridge924.principal F z + (V z) (F z) = 0 :=
    fun z hz => ⟨hVnorm z hz, hsystem z hz⟩
  obtain ⟨hGs, hGc, hsmooth, -, -, -⟩ :=
    supplied_cutoff_source 1 (Or.inl rfl) chi fixedM1 hM0 hc.1 hc.2.1 hc.2.2.1
      cutoff_support_ball hgrad F V K hK hF hV hF2 hsys
  obtain ⟨hsrc2, hsrcb⟩ :=
    KerRealLocalizedSourceNorm949.source_norm_bounds 1 (Or.inl rfl) chi fixedM1 hM0 hc.1
      hc.2.1 hc.2.2.1 cutoff_support_ball hgrad F V K hK hF hV hF2 hsys 2 (Or.inl rfl) hF2
  set h : Z → ℝ := fun q => ‖source chi F q‖ with hh_def
  have hhmeas : AEStronglyMeasurable h (volume : Measure Z) :=
    hsmooth.continuous.norm.aestronglyMeasurable
  obtain ⟨hY1, -, hY3, hY4, hY5⟩ :=
    KerRealFixedKernelYoung938.fixed_kernel_young h hhmeas (fun q => norm_nonneg _) hsrc2
  -- Pointwise bound on the good centers of `ball (3/4)`.
  have hpt : ∀ᵐ z ∂(volume.restrict (ball (3/4 : ℝ))),
      ‖F z‖^4 ≤ |∫ q : Z, KerRealTruncatedKernelMoments934.kernel (z-q) * h q|^4 := by
    rw [ae_restrict_iff' (KerRealLocalizedSourceNorm949.ball_measurable _)]
    filter_upwards [hY1] with z hint hz
    have hrep := KerRealCompactSmoothRightRepresentation971.compact_smooth_right_representation940
      (localized chi F) hGs hGc z
    have hGz : localized chi F z = F z := by
      show KerRealFixedCutoffs934.cutoff 0 z • F z = F z
      rw [cutoff_plateau_ball z hz, one_smul]
    have hle : ‖F z‖ ≤ ∫ q : Z, KerRealTruncatedKernelMoments934.kernel (z-q) * h q := by
      rw [← hGz, ← hrep.2]
      exact norm_integral_le_of_norm_le hint (ae_of_all _ (integrand_domination F z hz))
    have habs : ‖F z‖ ≤ |∫ q : Z, KerRealTruncatedKernelMoments934.kernel (z-q) * h q| :=
      hle.trans (le_abs_self _)
    exact pow_le_pow_left₀ (norm_nonneg _) habs 4
  have hB34 : ball (3/4 : ℝ) ⊆ ball 1 := ball_subset _ (Or.inr rfl)
  have hFmeas : AEStronglyMeasurable (fun z => ‖F z‖^4) (volume.restrict (ball (3/4 : ℝ))) :=
    ((hF.continuousOn.mono hB34).norm.pow 4).aestronglyMeasurable
      (KerRealLocalizedSourceNorm949.ball_measurable _)
  have hint4 : IntegrableOn (fun z => ‖F z‖^4) (ball (3/4 : ℝ)) volume := by
    refine Integrable.mono' hY3.integrableOn hFmeas ?_
    filter_upwards [hpt] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact hz
  refine ⟨hint4, ?_⟩
  have hI1 : (∫ z in ball (3/4 : ℝ), ‖F z‖^4 ∂volume) ≤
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
      (fixedM1 + K) * Real.sqrt (∫ z in ball 1, ‖F z‖^2 ∂volume) := hsrcb
  calc (∫ z in ball (3/4 : ℝ), ‖F z‖^4 ∂volume) ^ (1/4 : ℝ)
      ≤ (∫ z, |∫ q : Z, KerRealTruncatedKernelMoments934.kernel (z-q) * h q|^4) ^ (1/4 : ℝ) :=
        hroot
    _ ≤ KerRealTruncatedKernelMoments934.fixedD * Real.sqrt (∫ q : Z, (h q)^2) := hY4.trans hY5
    _ ≤ KerRealTruncatedKernelMoments934.fixedD *
          ((fixedM1 + K) * Real.sqrt (∫ z in ball 1, ‖F z‖^2 ∂volume)) :=
        mul_le_mul_of_nonneg_left hsq hD
    _ ≤ KerRealTruncatedKernelMoments934.fixedD * max 1 fixedM1 * (1+K) *
          Real.sqrt (∫ z in ball 1, ‖F z‖^2 ∂volume) := by
        rw [mul_assoc (KerRealTruncatedKernelMoments934.fixedD * max 1 fixedM1), mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hD
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (absorption fixedM1 K hK) (Real.sqrt_nonneg _)

end KerRealFirstLocalizationL4931

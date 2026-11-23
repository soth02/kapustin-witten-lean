import A3HeightSourceCore

noncomputable section
namespace KWA3HeightSourceGlobal
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWTargetSource KWMinimumTarget
open KWOrdinaryMiddleBand KWOrdinaryTransitionRegion KWTargetBentSupport
open KWA3HeightSourceCore KWTargetFermiCoreFiniteSource Set

/-- The literal two-strand approximation has a global zeroth-order source
bound in the physical Cartesian coordinates. The core, ordinary collar,
positive-height transition, and outside-support regions are all included.
This is stronger pointwise information than a weighted L2 source bound. -/
theorem small_global_source_height (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta) (hb1 : 1 < beta) (hb2 : beta < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ValidGeometry d s ∧ ∀ P ∈ halfSpace,
        ‖approximationSource d s P‖ ≤ C * amplitudeSize s / P 3 := by
  obtain ⟨eta0,heta0,hetaY,rt,hrt,Ct,hCt,hthin⟩ :=
    KWActualThinSourceBound.actual_thin_source_bound d hd hI.base.smooth hI.base.equation
      beta hb1 hb2 hI.secondOrder
  let eta := min eta0 1
  have heta : 0 < eta := lt_min heta0 (by norm_num)
  have heta_le : eta ≤ eta0 := min_le_left _ _
  have heta_one : eta ≤ 1 := min_le_right _ _
  obtain ⟨Cc,hCc,rc,hrc,hcore⟩ := small_core_source_height d hd beta hI hb1.le
  have hhalf : slabRegion d eta ⊆ halfSpace := fun _ hp => heta.trans_le hp.2.1
  obtain ⟨Ca,hCa,ra,hra,habove⟩ := KWPositiveHeightSource.compact_source_bound
    d hd hI.base.smooth hI.base.equation _ (slab_compact d hd eta) hhalf
  let C := Cc+Ct+2*d.Y*Ca
  have hY : 0 < d.Y := hd.2.2.2.2.1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,min rt (min rc ra),lt_min hrt (lt_min hrc hra),?_⟩
  intro s hs
  have hst := hs.trans_le (min_le_left _ _)
  have hsc := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsa := hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hg := (hcore s hsc).1
  have ha : 0 ≤ amplitudeSize s := by unfold amplitudeSize; positivity
  have hterm : 0 ≤ 2*d.Y*Ca := by positivity
  have hCcC : Cc ≤ C := by dsimp [C]; linarith
  have hCtC : Ct ≤ C := by dsimp [C]; linarith
  have hCaC : 2*d.Y*Ca ≤ C := by dsimp [C]; linarith
  refine ⟨hg,?_⟩
  intro P hP
  have hy : 0 < P 3 := hP
  by_cases hwin : boundaryPoint P ∈ window d
  · by_cases hhi : P 3 ≤ 2*d.Y
    · by_cases hlo : eta ≤ P 3
      · have hb := habove s hsa P ⟨hwin,hlo,hhi⟩
        apply hb.trans
        apply (le_div_iff₀ hy).mpr
        calc
          Ca*amplitudeSize s*P 3 ≤ Ca*amplitudeSize s*(2*d.Y) :=
            mul_le_mul_of_nonneg_left hhi (by positivity)
          _ = (2*d.Y*Ca)*amplitudeSize s := by ring
          _ ≤ C*amplitudeSize s := mul_le_mul_of_nonneg_right hCaC ha
      · have hlow : P 3 < eta := lt_of_not_ge hlo
        have hPY : P 3 < d.Y := (hlow.trans_le heta_le).trans hetaY
        have hc (j : Fin 2) (hm : P ∈ collarMap d s '' coreRegion d j) :
            ‖approximationSource d s P‖ ≤ C*amplitudeSize s/P 3 := by
          obtain ⟨p,hp,rfl⟩ := hm
          rw [collarMap_height]
          exact ((hcore s hsc).2 j p hp).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCcC ha) hp.2.1.le)
        rcases physical_low_cover d hd s hg P hwin hP hPY with h0|h1|ho
        · exact hc 0 h0
        · exact hc 1 h1
        · obtain ⟨p,hp,he⟩ := ho
          have hheight : p 3 = P 3 := by rw [←he,collarMap_height]
          have hext : extendPoint (boundaryPoint p) (p 3) = p := by ext i; fin_cases i <;> rfl
          have ht := hthin s hst (boundaryPoint p) hp.1 (p 3) hp.2.1
            (by rw [hheight]; exact hlow.trans_le heta_le)
          rw [hext,he,hheight] at ht
          have hpow : (P 3)^(beta-2) ≤ (P 3)⁻¹ := by
            simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_ge hy
              (hlow.le.trans heta_one) (show (-1 : ℝ) ≤ beta-2 by linarith)
          calc
            _ ≤ Ct*amplitudeSize s*(P 3)^(beta-2) := ht
            _ ≤ Ct*amplitudeSize s*(P 3)⁻¹ := mul_le_mul_of_nonneg_left hpow (by positivity)
            _ ≤ C*amplitudeSize s/P 3 := by
              rw [div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtC ha) (inv_nonneg.mpr hy.le)
    · rw [KWTargetApproximationSupport.source_high_zero d hd hI.base.smooth hI.base.equation
        s P (lt_of_not_ge hhi),norm_zero]
      positivity
  · rw [KWTargetApproximationSpatialSupport.source_outside_zero d hd hI.base.smooth
      hI.base.equation s hg P hP hwin,norm_zero]
    positivity

open KWAlignedAugmentedSource KWA3ConstantPrincipalRows

theorem zero_gauge_norm_le (E : Source) (p : Point) : ‖zeroGauge E p‖ ≤ ‖E p‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro r
  fin_cases r
  · exact norm_le_pi_norm (E p) 0
  · exact norm_le_pi_norm (E p) 1
  · exact norm_le_pi_norm (E p) 2
  · exact norm_le_pi_norm (E p) 3
  · exact norm_le_pi_norm (E p) 4
  · exact norm_le_pi_norm (E p) 5
  · exact norm_le_pi_norm (E p) 6
  · change ‖(0 : KWStaticKWAlgebra.Vec)‖ ≤ _
    simpa only [norm_zero] using norm_nonneg (E p)

/-- Appending the actual zero gauge source keeps the same height bound. -/
theorem small_physical_forcing_height (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta) (hb1 : 1 < beta) (hb2 : beta < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ∀ P ∈ halfSpace,
        ‖physicalForcing (approximation d s) P‖ ≤ C*amplitudeSize s/P 3 := by
  obtain ⟨C,hC,rho,hrho,h⟩ := small_global_source_height d hd beta hI hb1 hb2
  refine ⟨C,hC,rho,hrho,?_⟩
  intro s hs P hP
  change ‖augmentedSource (approximation d s) 0 P‖ ≤ _
  rw [augmented_zero]
  exact (zero_gauge_norm_le _ P).trans ((h s hs).2 P hP)

end KWA3HeightSourceGlobal

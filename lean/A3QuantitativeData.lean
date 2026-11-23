import A3QuantitativeLocalC0

noncomputable section
namespace KWA3QuantitativeData
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget KWRegularityImports
open KWA3QuantitativeLocalC0 KWA3HeightForcingLp KWA3HeightActualForcingLp
open KWA3HeightWeightedForcing KWA3UniformHeightBall KWA3EuclideanCoordinates
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3ConstantPrincipalRows
open KWA2AlignedQuadratic MeasureTheory Set Filter
open scoped ENNReal

theorem finite_bound_toReal (x b : ℝ≥0∞) (A : ℝ) (hA : 0 ≤ A)
    (hb : b ≠ ⊤) (hx : x ≤ ENNReal.ofReal A*b) : x.toReal ≤ A*b.toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) hx
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hA] using h

theorem localL4_ae (v u : Correction)
    (he : correctionValue v =ᵐ[halfSpaceMeasure] correctionValue u) (p : Point) :
    localL4 v p = localL4 u p := by
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_of_ae he] with q hq
  exact congrArg euclideanState hq

/-- All three real-valued data norms are controlled before the local
classical estimate is invoked. Their genuine memberships guard toReal. -/
theorem small_actual_local_data (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta) (hb1 : 1 < beta) (hb2 : beta < 2)
    (nu : ℝ) (hnu : 0 ≤ nu) (hnu1 : nu ≤ 1) (K : ℝ) (hK : 0 ≤ K)
    (H : ℝ) (hH : 0 ≤ H) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ∀ X : EnergyCarrier nu, ‖X‖ ≤ K*amplitudeSize s →
      ∀ v : Correction, SmoothCorrection v →
      correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) →
      ∀ p ∈ halfSpace, p 3 ≤ H →
        MemLp (euclideanState ∘ correctionValue v) 4
          (halfSpaceMeasure.restrict (euclideanBall p (p 3/4))) ∧
        MemLp (rescaledForcing p (physicalForcing (approximation d s))) 3 normalizedMeasure ∧
        MemLp (rescaledForcing p (physicalForcing (approximation d s))) 6 normalizedMeasure ∧
        localSize (approximation d s) v p ≤ A*amplitudeSize s*weight nu (p 3) := by
  obtain ⟨C4,hC4,r4,hr4,h4⟩ := uniform_height_ball_L4 d hd
  obtain ⟨Cf,hCf,rf,hrf,hf⟩ := small_actual_weighted_forcing_L3_L6 d hd beta hI hb1 hb2 H hH
  obtain ⟨_Cm,_hCm,rm,hrm,hm⟩ := small_actual_forcing_L3_L6 d hd beta hI hb1 hb2
  let b3 : ℝ≥0∞ := (volume normalizedBall)^(1/3 : ℝ)
  let b6 : ℝ≥0∞ := (volume normalizedBall)^(1/6 : ℝ)
  have hb3 : b3 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) normalizedBall_volume_finite.ne
  have hb6 : b6 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) normalizedBall_volume_finite.ne
  let A := C4*(5/4 : ℝ)^nu*K + Cf*(b3.toReal+b6.toReal)
  have hc : 0 ≤ (5/4 : ℝ)^nu := Real.rpow_nonneg (by norm_num) _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A,hA,min r4 (min rf rm),lt_min hr4 (lt_min hrf hrm),?_⟩
  intro s hs X hX v hv he p hp hpH
  have hs4 := hs.trans_le (min_le_left _ _)
  have hsrest := hs.trans_le (min_le_right _ _)
  have hsf := hsrest.trans_le (min_le_left _ _)
  have hsm := hsrest.trans_le (min_le_right _ _)
  have ha : 0 ≤ amplitudeSize s := by unfold amplitudeSize; positivity
  have hw : 0 ≤ weight nu (p 3) := (weight_bounds nu hnu p hp).1.le
  have hnorm : localL4 v p ≤ ENNReal.ofReal (C4*(5/4 : ℝ)^nu*weight nu (p 3)) *
      ENNReal.ofReal ‖X‖ := by
    rw [localL4_ae v _ he p]
    exact (h4 s hs4 nu hnu X p hp).2
  have hfinite : localL4 v p < ⊤ := hnorm.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hvmeas : AEStronglyMeasurable (euclideanState ∘ correctionValue v) halfSpaceMeasure :=
    (euclideanState.continuous.comp_continuousOn hv.continuousOn).aestronglyMeasurable
      KWA3SmoothCoreTools.halfSpace_open.measurableSet
  have hvr : (localL4 v p).toReal ≤ (C4*(5/4 : ℝ)^nu*K)*amplitudeSize s*weight nu (p 3) := by
    have hh := finite_bound_toReal _ _ _ (mul_nonneg (mul_nonneg hC4 hc) hw)
      ENNReal.ofReal_ne_top hnorm
    rw [ENNReal.toReal_ofReal (norm_nonneg X)] at hh
    calc
      _ ≤ (C4*(5/4 : ℝ)^nu*weight nu (p 3))*‖X‖ := hh
      _ ≤ (C4*(5/4 : ℝ)^nu*weight nu (p 3))*(K*amplitudeSize s) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg hC4 hc) hw)
      _ = _ := by ring
  obtain ⟨hf3,hf6⟩ := hf s hsf nu hnu1 p hp hpH
  have hfr3 := finite_bound_toReal _ b3 _ (mul_nonneg (mul_nonneg hCf ha) hw) hb3 hf3
  have hfr6 := finite_bound_toReal _ b6 _ (mul_nonneg (mul_nonneg hCf ha) hw) hb6 hf6
  refine ⟨⟨hvmeas.restrict,hfinite⟩,(hm s hsm p hp).1,(hm s hsm p hp).2.1,?_⟩
  change (localL4 v p).toReal + (forcingLp (approximation d s) p 3).toReal +
    (forcingLp (approximation d s) p 6).toReal ≤ _
  change (forcingLp (approximation d s) p 3).toReal ≤ _ at hfr3
  change (forcingLp (approximation d s) p 6).toReal ≤ _ at hfr6
  dsimp [A]
  nlinarith

end KWA3QuantitativeData

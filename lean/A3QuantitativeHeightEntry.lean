import A3QuantitativeData
import A3LocalizedUniformRadius
import A3BoundaryDecayControl

noncomputable section
namespace KWA3QuantitativeHeightEntry
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget KWRegularityImports
open KWA3QuantitativeLocalC0 KWA3QuantitativeData KWA3LocalizedUniformRadius
open KWA3BoundaryDecayWeight KWA3BoundaryDecayControl KWA3HeightWeightAbsorption
open KWA3EuclideanCoordinates KWA3PhysicalWeakField KWA3ApproximationSmooth
open KWAlignedAugmentedSource KWA2AlignedQuadratic MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The bend radius precedes ALL compact windows. Critical smallness on
each window is obtained by shrinking height, never by choosing a new bend.
The local classical C0 estimate and the smooth same-carrier solution remain
explicit inputs. No boundary conclusion or KW inverse is assumed. -/
theorem uniform_compact_quantitative_height (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta) (hb1 : 1 < beta) (hb2 : beta < 2)
    (nu : ℝ) (hnu : 0 < nu) (hnu1 : nu ≤ 1) (K : ℝ) (hK : 0 ≤ K)
    (hlocal : ClassicalLocalC0) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ W : Set BoundaryPoint, IsCompact W →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ eta : ℝ, 0 < eta ∧ ∀ s : Amplitude,
        amplitudeSize s < rho → ∀ X : EnergyCarrier nu, ‖X‖ ≤ K*amplitudeSize s →
        ∀ v : Correction, SmoothCorrection v →
        correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) →
        (∀ q ∈ halfSpace, augmentedSource (approximation d s) v q=0) →
        ∀ p ∈ halfSpace, boundaryPoint p ∈ W → p 3 < eta →
          p 3 * ‖euclideanState (correctionValue v p)‖ ≤ C*amplitudeSize s*weight nu (p 3) := by
  obtain ⟨A,hA,rd,hrd,hdata⟩ := small_actual_local_data d hd beta hI hb1 hb2
    nu hnu.le hnu1 K hK 1 (by norm_num)
  obtain ⟨rc,hrc,hcoef⟩ := uniform_localized_coefficient_radius d hd hI.base
  obtain ⟨rb,hrb,hbackground⟩ := small_approximation_smooth d hd hI.base.smooth
  let rho := min 1 (min rd (min rc rb))
  refine ⟨rho,lt_min zero_lt_one (lt_min hrd (lt_min hrc hrb)),?_⟩
  intro W hW
  obtain ⟨M,hM,hMbound⟩ := hcoef W hW 1 (by norm_num)
  obtain ⟨eps,heps,C,hC,hestimate⟩ := hlocal M hM
  obtain ⟨delta,hdelta,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (weight_eventually_small nu A eps hnu heps)
  refine ⟨C*(A+A^2),mul_nonneg hC (by positivity),min 1 delta,
    lt_min zero_lt_one hdelta,?_⟩
  intro s hs X hX v hv he hrows p hp hpW hpeta
  have hs1 : amplitudeSize s ≤ 1 := (hs.trans_le (min_le_left _ _)).le
  have hsrest := hs.trans_le (min_le_right _ _)
  have hsd := hsrest.trans_le (min_le_left _ _)
  have hsrest2 := hsrest.trans_le (min_le_right _ _)
  have hsc := hsrest2.trans_le (min_le_left _ _)
  have hsb := hsrest2.trans_le (min_le_right _ _)
  have hp1 : p 3 ≤ 1 := (hpeta.trans_le (min_le_left _ _)).le
  have hpdelta := hpeta.trans_le (min_le_right _ _)
  obtain ⟨hv4,hf3,hf6,hAsize⟩ := hdata s hsd X hX v hv he p hp hp1
  have ha : 0 ≤ amplitudeSize s := by unfold amplitudeSize; positivity
  have hw : 0 ≤ weight nu (p 3) := (weight_bounds nu hnu.le p hp).1.le
  have hsize_small : localSize (approximation d s) v p ≤ eps := by
    apply hAsize.trans
    have hh : A*weight nu (p 3) < eps := hsmall ⟨hp,hpdelta⟩
    have ham : A*amplitudeSize s*weight nu (p 3) ≤ A*weight nu (p 3) := by
      nlinarith [mul_nonneg hA hw]
    exact ham.trans hh.le
  have hvsmall : (localL4 v p).toReal ≤ eps := by
    have hf3n := ENNReal.toReal_nonneg (a := forcingLp (approximation d s) p 3)
    have hf6n := ENNReal.toReal_nonneg (a := forcingLp (approximation d s) p 6)
    unfold localSize at hsize_small
    linarith
  have hpoint := hestimate (approximation d s) v (hbackground s hsb) hv p hp
    (fun q hq => hrows q (KWA3HeightBallWeight.height_ball_bounds p q hp hq).1)
    (hMbound s hsc p hp hpW hp1) hv4 hf3 hf6 hvsmall
  exact hpoint.trans (quadratic_estimate_absorption nu (p 3) (amplitudeSize s)
    A (localSize (approximation d s) v p) C hnu.le hp ha hs1 hA
      (localSize_nonneg _ _ _) hC hAsize)

/-- A fixed small bend and any smooth solved representative of its original
carrier satisfy the concrete height control on every compact window. -/
theorem small_actual_compact_height_control (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta) (hb1 : 1 < beta) (hb2 : beta < 2)
    (nu : ℝ) (hnu : 0 < nu) (hnu1 : nu ≤ 1) (K : ℝ) (hK : 0 ≤ K)
    (hlocal : ClassicalLocalC0) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ X : EnergyCarrier nu, ‖X‖ ≤ K*amplitudeSize s →
      ∀ v : Correction, SmoothCorrection v →
      correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) →
      (∀ q ∈ halfSpace, augmentedSource (approximation d s) v q=0) →
      CompactHeightControl v nu := by
  obtain ⟨rho,hrho,h⟩ := uniform_compact_quantitative_height d hd beta hI hb1 hb2
    nu hnu hnu1 K hK hlocal
  refine ⟨rho,hrho,?_⟩
  intro s hs X hX v hv he hrows W hW
  obtain ⟨C,hC,eta,heta,hb⟩ := h W hW
  refine ⟨C*amplitudeSize s,mul_nonneg hC (by unfold amplitudeSize; positivity),eta,heta,?_⟩
  exact hb s hs X hX v hv he hrows

end KWA3QuantitativeHeightEntry

import A3EndFieldSize

noncomputable section
namespace KWA3EndLocalConsumer
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWTargetEnergy
open KWAlignedAugmentedSource KWA3ConstantPrincipalRows KWA3EuclideanCoordinates
open KWA3HeightForcingLp KWA3QuantitativeLocalC0 KWA3EndFieldSize
open MeasureTheory Set Filter
open scoped ENNReal

theorem forcing_zero_norm (B : Correction) (p : Point)
    (hz : ∀ z ∈ normalizedBall, physicalForcing B (p+(p 3) • z)=0)
    (r : ℝ≥0∞) :
    MemLp (rescaledForcing p (physicalForcing B)) r normalizedMeasure ∧
      forcingLp B p r=0 := by
  have he : rescaledForcing p (physicalForcing B) =ᵐ[normalizedMeasure] 0 := by
    filter_upwards [ae_restrict_mem normalizedBall_measurable] with z hz'
    simp [rescaledForcing,hz z hz']
  exact ⟨(memLp_congr_ae he).mpr MemLp.zero,by
    unfold forcingLp
    rw [eLpNorm_congr_ae he,eLpNorm_zero]⟩

/-- Finite exterior data plus the SAME classical local C0 estimate imply
the literal full four-dimensional target end filter. No rate or transverse
end expansion enters. Subsequent actual suppliers discharge these data. -/
theorem E1_of_exterior_local_data (d : Data) (B v : Correction)
    (hB : SmoothCorrection B) (hv : SmoothCorrection v)
    (hlocal : ClassicalLocalC0)
    (hrows : ∀ q ∈ halfSpace, augmentedSource B v q=0)
    (hmem : ∀ p ∈ halfSpace, MemLp (euclideanState ∘ correctionValue v) 4
      (halfSpaceMeasure.restrict (euclideanBall p (p 3/4))))
    (hsmall : ∀ eps : ℝ, 0 < eps → ∀ᶠ D : ℝ in atTop,
      ∀ p ∈ halfSpace, D < radius p → (localL4 v p).toReal < eps)
    (D0 M : ℝ) (hM : 0 ≤ M)
    (hcoeff : ∀ p ∈ halfSpace, D0 < radius p → ∀ z ∈ normalizedBall,
      ‖p 3 • physicalCoefficient B (p+(p 3) • z)‖ ≤ M)
    (hforce : ∀ p ∈ halfSpace, D0 < radius p → ∀ z ∈ normalizedBall,
      physicalForcing B (p+(p 3) • z)=0)
    (hstatic : ∀ p ∈ halfSpace, D0 < radius p →
      correctionValue B p=correctionValue (staticBackground d) p) :
    E1 d (addCorrection B v) := by
  obtain ⟨eta,heta,C,hC,hestimate⟩ := hlocal M hM
  intro delta hdelta
  let eps := min eta (min 1 (delta/(2*(C+1))))
  have heps : 0 < eps := lt_min heta (lt_min zero_lt_one (by positivity))
  filter_upwards [hsmall eps heps,eventually_ge_atTop D0] with D hD hD0 p hp hpD
  have hp0 := lt_of_le_of_lt hD0 hpD
  have hx := hD p hp hpD
  have hx0 : 0 ≤ (localL4 v p).toReal := ENNReal.toReal_nonneg
  have hxe : (localL4 v p).toReal ≤ eta := hx.le.trans (min_le_left _ _)
  have hx1 : (localL4 v p).toReal ≤ 1 :=
    hx.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxd : (localL4 v p).toReal < delta/(2*(C+1)) :=
    hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hf3,hz3⟩ := forcing_zero_norm B p (hforce p hp hp0) 3
  obtain ⟨hf6,hz6⟩ := forcing_zero_norm B p (hforce p hp hp0) 6
  have hbound := hestimate B v hB hv p hp
    (fun q hq => hrows q (KWA3HeightBallWeight.height_ball_bounds p q hp hq).1)
    (hcoeff p hp hp0) (hmem p hp) hf3 hf6 hxe
  simp only [localSize,hz3,hz6,ENNReal.toReal_zero,add_zero] at hbound
  have hlast : C*((localL4 v p).toReal+(localL4 v p).toReal^2) < delta := by
    have ht := (lt_div_iff₀ (by positivity : 0 < 2*(C+1))).mp hxd
    nlinarith [mul_nonneg hC (mul_nonneg hx0 (sub_nonneg.mpr hx1))]
  rw [fieldSize_eq]
  have hvp : correctionValue (subtractCorrection (addCorrection B v) (staticBackground d)) p =
      correctionValue v p := by
    have hs := hstatic p hp hp0
    change (B.1 p+v.1 p-(staticBackground d).1 p,
      B.2 p+v.2 p-(staticBackground d).2 p) = _
    rw [show B.1 p=(staticBackground d).1 p from congrArg Prod.fst hs,
      show B.2 p=(staticBackground d).2 p from congrArg Prod.snd hs]
    exact Prod.ext (by change _ = v.1 p; simp) (by change _ = v.2 p; simp)
  rw [hvp]
  exact hbound.trans_lt hlast

end KWA3EndLocalConsumer

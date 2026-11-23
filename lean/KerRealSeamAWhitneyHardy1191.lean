import KerRealSectorTwoSeamAdapter1183

/-!
# J10 seam (a) unit SA2 (1191): Whitney-ball L² bound of the sector-2 coordinates from the Hardy integral

Contract: accepted `KerRealSeamAPort1186.SA2_stmt` (src/KerRealSeamAPortContract1186.lean:98-103, sha256 ac188a95…4fce).
This module does NOT import the contract skeleton. `Hardy1172` (contract src :43-44) and `hardy2` (src :49-50) are
restated verbatim under this namespace, with the same `open` lines, so the check unit closes the contract statement
by definitional unfolding. Proof shape copied from the accepted sector-3 `KerRealLocalHardy995.local_hardy995`
(not imported). Unlike 995 there is no smoothness hypothesis: the a.e.-strong measurability of the unweighted
integrand on the ball is recovered from the Hardy integrand times the continuous factor `(z 2)^2`.
-/

set_option autoImplicit false

namespace KerRealSeamAWhitneyHardy1191

open MeasureTheory Set
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation
open KerRealSectorTwoSeamAdapter1183

/-- Verbatim from contract src :43-44: the `Hd(f) < ∞` clause of accepted Written 1172 (i). -/
def Hardy1172 (f : Field) : Prop :=
  Integrable (fun z : SpatialPoint => (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2) spatialMeasure

/-- Verbatim from contract src :49-50: `Hd(f) = (∫_H Σ_{k<6} (co 2 k f)² / (z 2)²)^{1/2}`. -/
noncomputable def hardy2 (f : Field) : ℝ :=
  Real.sqrt (∫ z, (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2 ∂spatialMeasure)

/-- The ball `ball908 c R` is measurable (it is `{0 < R} ∩ {Σ (z j - c j)² < R²}`). -/
theorem ballMeasurable_whitneyHardy1191 (c : SpatialPoint) (R : ℝ) :
    MeasurableSet (KerRealLocalSystem974.ball908 c R) := by
  have hcont : Continuous (fun z : SpatialPoint => ∑ j : Fin 3, (z j - c j) ^ 2) :=
    continuous_finset_sum _ fun j _ => ((continuous_apply j).sub continuous_const).pow 2
  have h1 : MeasurableSet {z : SpatialPoint | 0 < R} := MeasurableSet.const _
  have h2 : MeasurableSet {z : SpatialPoint | (∑ j : Fin 3, (z j - c j) ^ 2) < R ^ 2} :=
    measurableSet_lt (f := fun z : SpatialPoint => ∑ j : Fin 3, (z j - c j) ^ 2)
      (g := fun _ => R ^ 2) hcont.measurable measurable_const
  exact h1.inter h2

/-- Height enclosure on the Whitney ball: `3 c₂/4 < z₂ < 5 c₂/4`. -/
theorem ballHeight_whitneyHardy1191 (c z : SpatialPoint) (hc : 0 < c 2)
    (hz : z ∈ KerRealLocalSystem974.ball908 c (c 2 / 4)) :
    3 * c 2 / 4 < z 2 ∧ z 2 < 5 * c 2 / 4 := by
  obtain ⟨_, hs⟩ := hz
  have hsum : (z 2 - c 2) ^ 2 ≤ ∑ j : Fin 3, (z j - c j) ^ 2 := by
    rw [Fin.sum_univ_three]
    linarith [sq_nonneg (z 0 - c 0), sq_nonneg (z 1 - c 1)]
  have hlt : (z 2 - c 2) ^ 2 < (c 2 / 4) ^ 2 := lt_of_le_of_lt hsum hs
  constructor
  · by_contra h
    push_neg at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h), mul_nonneg (sub_nonneg.mpr h) hc.le]
  · by_contra h
    push_neg at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h), mul_nonneg (sub_nonneg.mpr h) hc.le]

/-- The Whitney ball lies in the upper half space. -/
theorem ballSubset_whitneyHardy1191 (c : SpatialPoint) (hc : 0 < c 2) :
    KerRealLocalSystem974.ball908 c (c 2 / 4) ⊆ spatialH := fun z hz => by
  have h := (ballHeight_whitneyHardy1191 c z hc hz).1
  show 0 < z 2
  linarith

/-- Pointwise comparison on the ball: `Σ co² ≤ (5 c₂/4)² · Σ co² / z₂²`. -/
theorem pointwise_whitneyHardy1191 (f : Field) (c z : SpatialPoint) (hc : 0 < c 2)
    (hz : z ∈ KerRealLocalSystem974.ball908 c (c 2 / 4)) :
    (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) ≤
      (5 * c 2 / 4) ^ 2 * ((∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2) := by
  obtain ⟨hz0, hz1⟩ := ballHeight_whitneyHardy1191 c z hc hz
  have hzpos : 0 < z 2 := by linarith
  have hsq : 0 < (z 2) ^ 2 := by positivity
  have hle : (z 2) ^ 2 ≤ (5 * c 2 / 4) ^ 2 := by nlinarith
  have hn : 0 ≤ ∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [mul_div_assoc', le_div_iff₀ hsq]
  nlinarith [mul_le_mul_of_nonneg_left hle hn]

/-- Unit SA2 (contract `KerRealSeamAPort1186.SA2_stmt`, src :98-103), stated with the restated
`Hardy1172` and `hardy2`. -/
theorem seamA_SA2_whitneyHardy1191 :
    ∀ f : Field, Hardy1172 f → ∀ c : SpatialPoint, 0 < c 2 →
      IntegrableOn (fun z : SpatialPoint => ∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2)
        (KerRealLocalSystem974.ball908 c (c 2 / 4)) volume ∧
      (∫ z in KerRealLocalSystem974.ball908 c (c 2 / 4), ∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2)
        ≤ (5 * c 2 / 4) ^ 2 * hardy2 f ^ 2 := by
  intro f hG c hc
  have hGi : Integrable
      (fun z : SpatialPoint => (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2) spatialMeasure := hG
  have hB : MeasurableSet (KerRealLocalSystem974.ball908 c (c 2 / 4)) :=
    ballMeasurable_whitneyHardy1191 c (c 2 / 4)
  have hBH : KerRealLocalSystem974.ball908 c (c 2 / 4) ⊆ spatialH := ballSubset_whitneyHardy1191 c hc
  -- spatialMeasure = volume.restrict spatialH, and the ball lies in spatialH
  have hmeas : spatialMeasure.restrict (KerRealLocalSystem974.ball908 c (c 2 / 4)) =
      volume.restrict (KerRealLocalSystem974.ball908 c (c 2 / 4)) := by
    unfold spatialMeasure
    exact Measure.restrict_restrict_of_subset hBH
  have hGB : IntegrableOn
      (fun z : SpatialPoint => (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2)
      (KerRealLocalSystem974.ball908 c (c 2 / 4)) volume := by
    have h := hGi.restrict (s := KerRealLocalSystem974.ball908 c (c 2 / 4))
    rwa [hmeas] at h
  have hKGB : IntegrableOn
      (fun z : SpatialPoint =>
        (5 * c 2 / 4) ^ 2 * ((∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2))
      (KerRealLocalSystem974.ball908 c (c 2 / 4)) volume :=
    Integrable.const_mul hGB _
  -- a.e.-strong measurability of the unweighted integrand: (Hardy integrand) * (z 2)^2 on the ball
  have hz2 : AEStronglyMeasurable (fun z : SpatialPoint => (z 2) ^ 2)
      (volume.restrict (KerRealLocalSystem974.ball908 c (c 2 / 4))) :=
    (((continuous_apply 2).pow 2 : Continuous fun z : SpatialPoint => (z 2) ^ 2).measurable).aestronglyMeasurable
  have hmeasg : AEStronglyMeasurable
      (fun z : SpatialPoint => ∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2)
      (volume.restrict (KerRealLocalSystem974.ball908 c (c 2 / 4))) := by
    refine ((Integrable.aestronglyMeasurable hGB).mul hz2).congr ?_
    filter_upwards [ae_restrict_mem hB] with z hz
    have hzpos : 0 < z 2 := hBH hz
    show (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2 * (z 2) ^ 2 =
      ∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hzpos.ne')
  have hLoc : IntegrableOn (fun z : SpatialPoint => ∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2)
      (KerRealLocalSystem974.ball908 c (c 2 / 4)) volume := by
    refine Integrable.mono' hKGB hmeasg ?_
    refine ae_restrict_of_forall_mem hB ?_
    intro z hz
    show ‖∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2‖ ≤
      (5 * c 2 / 4) ^ 2 * ((∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    exact pointwise_whitneyHardy1191 f c z hc hz
  refine ⟨hLoc, ?_⟩
  have hnn : 0 ≤ ∫ z, (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2 ∂spatialMeasure :=
    integral_nonneg fun z => div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (sq_nonneg _)
  have hsqrt : hardy2 f ^ 2 =
      ∫ z, (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2 ∂spatialMeasure := by
    unfold hardy2
    exact Real.sq_sqrt hnn
  have hsub : (∫ z in KerRealLocalSystem974.ball908 c (c 2 / 4),
      (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2 ∂volume) ≤
      ∫ z, (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2 ∂spatialMeasure := by
    rw [← hmeas]
    exact setIntegral_le_integral hGi
      (Filter.Eventually.of_forall fun z =>
        div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (sq_nonneg _))
  have hK : 0 ≤ (5 * c 2 / 4) ^ 2 := sq_nonneg _
  calc (∫ z in KerRealLocalSystem974.ball908 c (c 2 / 4), ∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2)
      ≤ ∫ z in KerRealLocalSystem974.ball908 c (c 2 / 4),
          (5 * c 2 / 4) ^ 2 * ((∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2) :=
        setIntegral_mono_on hLoc hKGB hB fun z hz => pointwise_whitneyHardy1191 f c z hc hz
    _ = (5 * c 2 / 4) ^ 2 * ∫ z in KerRealLocalSystem974.ball908 c (c 2 / 4),
          (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2 :=
        integral_const_mul _ _
    _ ≤ (5 * c 2 / 4) ^ 2 *
          ∫ z, (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2 ∂spatialMeasure :=
        mul_le_mul_of_nonneg_left hsub hK
    _ = (5 * c 2 / 4) ^ 2 * hardy2 f ^ 2 := by rw [hsqrt]

end KerRealSeamAWhitneyHardy1191

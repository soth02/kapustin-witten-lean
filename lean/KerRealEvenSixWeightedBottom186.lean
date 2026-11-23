import KerRealEvenSixWeightedPairTrace186
import KerRealEvenSixPrimitiveTrace186
import KerRealEvenSixCompactTestTransfer1226
import KerRealEvenSixDefectSmoothness1227
import KerRealEvenSixElimination1231

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealEvenSixWeightedBottom186
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

/-- Exact complex-multiplication norm identity for the polynomial part `G2`. -/
theorem g2_norm_sq (P Q a b : ℝ) :
    ‖pair (P * a - Q * b) (Q * a + P * b)‖^2 = (P^2 + Q^2) * ‖pair a b‖^2 := by
  rw [KerRealEvenSixFieldPairTraces1229.pair_norm_sq,
    KerRealEvenSixFieldPairTraces1229.pair_norm_sq]
  ring

/-- Pointwise split bound `‖G1 + G2‖² ≤ 2‖G1‖² + 2‖G2‖²` with the exact `G2` identity. -/
theorem split_bound (A B P Q a b : ℝ) :
    ‖pair (A + P * a - Q * b) (B + Q * a + P * b)‖^2 ≤
      2 * ‖pair A B‖^2 + 2 * ((P^2 + Q^2) * ‖pair a b‖^2) := by
  rw [← g2_norm_sq]
  simp only [KerRealEvenSixFieldPairTraces1229.pair_norm_sq]
  nlinarith [sq_nonneg (A - (P * a - Q * b)), sq_nonneg (B - (Q * a + P * b))]

theorem pairValue_norm_sq (v : PairValue) : ‖v‖^2 = ‖pair (v 0) (v 1)‖^2 := by
  rw [KerRealEvenSixFieldPairTraces1229.pair_norm_sq]
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Generic compact squeeze for squared slice norms. -/
theorem compact_squeeze (K : Set (Fin 2 → ℝ)) (hK : IsCompact K)
    (W G H : ℝ → (Fin 2 → ℝ) → PairValue) (M : ℝ)
    (hcW : ∀ y : ℝ, 0 < y → Continuous (W y))
    (hcG : ∀ y : ℝ, 0 < y → Continuous (G y))
    (hcH : ∀ y : ℝ, 0 < y → Continuous (H y))
    (hpt : ∀ y : ℝ, 0 < y → ∀ q ∈ K,
      ‖W y q‖^2 ≤ 2 * ‖G y q‖^2 + 2 * (M * ‖H y q‖^2))
    (hG : Tendsto (fun y : ℝ => ∫ q in K, ‖G y q‖^2) (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hH : Tendsto (fun y : ℝ => ∫ q in K, ‖H y q‖^2) (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto (fun y : ℝ => ∫ q in K, ‖W y q‖^2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hu := (hG.const_mul 2).add ((hH.const_mul M).const_mul 2)
  simp only [mul_zero, add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Filter.Eventually.of_forall (fun y => integral_nonneg (fun q => sq_nonneg _))
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := hy
    have hiW : IntegrableOn (fun q => ‖W y q‖^2) K :=
      ((hcW y hy').norm.pow 2).continuousOn.integrableOn_compact hK
    have hiG : IntegrableOn (fun q => ‖G y q‖^2) K :=
      ((hcG y hy').norm.pow 2).continuousOn.integrableOn_compact hK
    have hiH : IntegrableOn (fun q => ‖H y q‖^2) K :=
      ((hcH y hy').norm.pow 2).continuousOn.integrableOn_compact hK
    have hiG2 : IntegrableOn (fun q => 2 * ‖G y q‖^2) K :=
      (continuous_const.mul ((hcG y hy').norm.pow 2)).continuousOn.integrableOn_compact hK
    have hiH2 : IntegrableOn (fun q => 2 * (M * ‖H y q‖^2)) K :=
      (continuous_const.mul (continuous_const.mul ((hcH y hy').norm.pow 2))).continuousOn.integrableOn_compact hK
    have hiR : IntegrableOn (fun q => 2 * ‖G y q‖^2 + 2 * (M * ‖H y q‖^2)) K :=
      ((continuous_const.mul ((hcG y hy').norm.pow 2)).add
        (continuous_const.mul (continuous_const.mul ((hcH y hy').norm.pow 2)))).continuousOn.integrableOn_compact hK
    have hle : ∫ q in K, ‖W y q‖^2 ≤ ∫ q in K, (2 * ‖G y q‖^2 + 2 * (M * ‖H y q‖^2)) :=
      setIntegral_mono_on hiW hiR hK.measurableSet (hpt y hy')
    have heq : ∫ q in K, (2 * ‖G y q‖^2 + 2 * (M * ‖H y q‖^2)) =
        (2 * ∫ q in K, ‖G y q‖^2) + 2 * (M * ∫ q in K, ‖H y q‖^2) := by
      rw [integral_add hiG2 hiH2, integral_const_mul, integral_const_mul, integral_const_mul]
    exact hle.trans_eq heq

/-- `P² + Q²` at height `y` equals its value at height `1` (depends on `(q 0, q 1)` only). -/
theorem polySq_height (d : Data) (q : Fin 2 → ℝ) (y : ℝ) :
    polyP d ![q 0,q 1,y]^2 + polyQ ![q 0,q 1,y]^2 =
      polyP d ![q 0,q 1,1]^2 + polyQ ![q 0,q 1,1]^2 := by
  simp [polyP, polyQ]

theorem polySq_continuous (d : Data) :
    Continuous (fun q : Fin 2 → ℝ => polyP d ![q 0,q 1,1]^2 + polyQ ![q 0,q 1,1]^2) := by
  have hc : Continuous (fun q : Fin 2 → ℝ => (![q 0,q 1,1] : SpatialPoint)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hm : MapsTo (fun q : Fin 2 → ℝ => (![q 0,q 1,1] : SpatialPoint)) univ spatialH := by
    intro q _
    exact (by norm_num : (0 : ℝ) < 1)
  have hP := (KerRealDefectCalculus1227.polyP_smooth d).continuousOn.comp hc.continuousOn hm
  have hQ := KerRealDefectCalculus1227.polyQ_smooth.continuousOn.comp hc.continuousOn hm
  rw [continuous_iff_continuousOn_univ]
  exact (hP.pow 2).add (hQ.pow 2)

/-- (a) CompactL2Zero of the whole weighted defect. -/
theorem weighted_defect_compact186 (hb : BottomTrace) (d : Data)
    (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure)
    (hphi : PairSmooth (phi f)) :
    KerRealEvenSixCompactTestTransfer1226.CompactL2Zero
      (KerRealEvenSixDefectSmoothness1227.weightedDefect d f) := by
  intro K hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (polySq_continuous d).continuousOn
  have hw := KerRealDefectCalculus1227.weight_smooth d hs.1
  have hc4 := KerRealDefectCalculus1227.co_smooth hf 2 4
  have hc5 := KerRealDefectCalculus1227.co_smooth hf 2 5
  have hG1 : PairSmooth (fun z => pair
      (weight d z * ((Real.sqrt 2)⁻¹ * co 2 4 f z))
      (weight d z * ((Real.sqrt 2)⁻¹ * co 2 5 f z))) :=
    KerRealDefectCalculus1227.pair_smooth
    (hw.mul (contDiffOn_const.mul hc4)) (hw.mul (contDiffOn_const.mul hc5))
  have hWs := (KerRealEvenSixDefectSmoothness1227.defect_smoothness1227 d hs f hf hphi).2
  have h1 := KerRealEvenSixWeightedPairTrace186.weighted_pair_compact186 hb d hs f hf hE K hK
  have h2 := KerRealEvenSixPrimitiveTrace186.primitive_compact_trace186 f hf hE hphi K hK
  refine compact_squeeze K hK
    (fun y q => KerRealEvenSixDefectSmoothness1227.weightedDefect d f ![q 0,q 1,y])
    (fun y q => pair (weight d ![q 0,q 1,y] * ((Real.sqrt 2)⁻¹ * co 2 4 f ![q 0,q 1,y]))
      (weight d ![q 0,q 1,y] * ((Real.sqrt 2)⁻¹ * co 2 5 f ![q 0,q 1,y])))
    (fun y q => phi f ![q 0,q 1,y]) M
    (fun y hy => KerRealEvenSixCompactTestTransfer1226.slice_continuous _ hWs hy)
    (fun y hy => KerRealEvenSixCompactTestTransfer1226.slice_continuous _ hG1 hy)
    (fun y hy => KerRealEvenSixCompactTestTransfer1226.slice_continuous _ hphi hy)
    ?_ h1 h2
  intro y _ q hq
  beta_reduce
  have hPQ : polyP d ![q 0,q 1,y]^2 + polyQ ![q 0,q 1,y]^2 ≤ M := by
    rw [polySq_height]
    have hMq := hM q hq
    rw [Real.norm_eq_abs] at hMq
    exact (le_abs_self _).trans hMq
  have hsplit := split_bound
    (weight d ![q 0,q 1,y] * ((Real.sqrt 2)⁻¹ * co 2 4 f ![q 0,q 1,y]))
    (weight d ![q 0,q 1,y] * ((Real.sqrt 2)⁻¹ * co 2 5 f ![q 0,q 1,y]))
    (polyP d ![q 0,q 1,y]) (polyQ ![q 0,q 1,y])
    (phi f ![q 0,q 1,y] 0) (phi f ![q 0,q 1,y] 1)
  rw [← pairValue_norm_sq (phi f ![q 0,q 1,y])] at hsplit
  have hn := mul_le_mul_of_nonneg_right hPQ (sq_nonneg ‖phi f ![q 0,q 1,y]‖)
  refine hsplit.trans ?_
  linarith

/-- (b)+(c) The weighted bottom-test premise of 1231. -/
theorem weighted_bottom_tests186 (hb : BottomTrace) (d : Data)
    (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure)
    (hphi : PairSmooth (phi f)) :
    KerRealEvenSixElimination1231.BottomTests
      (KerRealEvenSixDefectSmoothness1227.weightedDefect d f) := by
  exact KerRealEvenSixCompactTestTransfer1226.compact_l2_test_transfer1226 _
    (KerRealEvenSixDefectSmoothness1227.defect_smoothness1227 d hs f hf hphi).2
    (weighted_defect_compact186 hb d hs f hf hE hphi)

end KerRealEvenSixWeightedBottom186

import KerRealEvenSixPrimitiveTrace186
import KerRealTestDerivative186
import KerRealEvenSixFieldPairTraces1229
import KerRealEvenSixCompactTestTransfer1226
import KerRealEvenSixHorizontalIBP1226
import KerRealEvenSixElimination1231

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealEvenSixHorizontalBottom186
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology
open KerRealDefectCalculus1227

theorem scalar_slice_product_integrable (g : SpatialPoint → ℝ)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH)
    (test : (Fin 2 → ℝ) → ℝ) (ht : Continuous test) (hc : HasCompactSupport test)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun q : Fin 2 → ℝ => g ![q 0,q 1,y] * test q) := by
  have hi : Continuous (fun q : Fin 2 → ℝ => (![q 0,q 1,y] : SpatialPoint)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact ((hg.continuousOn.comp_continuous hi
    (fun q => by simpa [spatialH] using hy)).mul ht).integrable_of_hasCompactSupport hc.mul_left

theorem horizontal_slice_identities (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (hphi : PairSmooth (phi f))
    (test : (Fin 2 → ℝ) → ℝ) (ht : ContDiff ℝ (∞ : WithTop ℕ∞) test)
    (hc : HasCompactSupport test) {y : ℝ} (hy : 0 < y) :
    ((∫ q : Fin 2 → ℝ, KerRealEvenSixDefectSmoothness1227.horizontalDefect f ![q 0,q 1,y] 0 * test q) =
      (∫ q : Fin 2 → ℝ, co 2 0 f ![q 0,q 1,y] * test q) +
      (∫ q : Fin 2 → ℝ, phi f ![q 0,q 1,y] 0 * deriv (fun t => test ![q 0,t]) (q 1)) +
      (∫ q : Fin 2 → ℝ, phi f ![q 0,q 1,y] 1 * deriv (fun t => test ![t,q 1]) (q 0))) ∧
    ((∫ q : Fin 2 → ℝ, KerRealEvenSixDefectSmoothness1227.horizontalDefect f ![q 0,q 1,y] 1 * test q) =
      (∫ q : Fin 2 → ℝ, co 2 1 f ![q 0,q 1,y] * test q) -
      (∫ q : Fin 2 → ℝ, phi f ![q 0,q 1,y] 0 * deriv (fun t => test ![t,q 1]) (q 0)) +
      (∫ q : Fin 2 → ℝ, phi f ![q 0,q 1,y] 1 * deriv (fun t => test ![q 0,t]) (q 1))) := by
  have ha (k : ℕ) := scalar_slice_product_integrable _ (co_smooth hf 2 k) test ht.continuous hc hy
  have hd (j : Fin 3) (k : Fin 2) := scalar_slice_product_integrable _
    (pair_derivative_component_smooth hphi j k) test ht.continuous hc hy
  have ib (k : Fin 2) := KerRealEvenSixHorizontalIBP1226.horizontal_ibp1226
    (phi f) hphi y hy k test ht hc
  have es0 := integral_sub (ha 0) ((hd 1 0).add (hd 0 1))
  have ea0 := integral_add (hd 1 0) (hd 0 1)
  have es1 := integral_sub (ha 1) ((hd 0 0).neg.add (hd 1 1))
  have ea1 := integral_add (hd 0 0).neg (hd 1 1)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at es0 ea0 es1 ea1
  constructor
  · simp [KerRealEvenSixDefectSmoothness1227.horizontalDefect, pair,
      Matrix.cons_val_zero, sub_mul, add_mul]
    rw [es0, ea0, (ib 0).2, (ib 1).1]
    ring
  · simp [KerRealEvenSixDefectSmoothness1227.horizontalDefect, pair,
      Matrix.cons_val_one, Matrix.cons_val_zero, sub_mul, add_mul, neg_mul]
    rw [es1, ea1, integral_neg, (ib 0).1, (ib 1).2]
    ring

theorem horizontal_bottom_tests186 (hb : BottomTrace) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure)
    (hphi : PairSmooth (phi f)) :
    KerRealEvenSixElimination1231.BottomTests
      (KerRealEvenSixDefectSmoothness1227.horizontalDefect f) := by
  have hA := KerRealEvenSixCompactTestTransfer1226.compact_l2_test_transfer1226
    (fun z => pair (co 2 0 f z) (co 2 1 f z))
    (pair_smooth (co_smooth hf 2 0) (co_smooth hf 2 1))
    (KerRealEvenSixFieldPairTraces1229.field_pair_traces1229 hb f hf hE).1
  have hp := KerRealEvenSixCompactTestTransfer1226.compact_l2_test_transfer1226
    (phi f) hphi (KerRealEvenSixPrimitiveTrace186.primitive_compact_trace186 f hf hE hphi)
  intro k test ht hc
  have hd := KerRealTestDerivative186.test_deriv_admissible186 test ht hc
  have h0 := hp 0 _ hd.1.1 hd.1.2
  have h1 := hp 1 _ hd.1.1 hd.1.2
  have h2 := hp 0 _ hd.2.1 hd.2.2
  have h3 := hp 1 _ hd.2.1 hd.2.2
  fin_cases k
  · have hh := ((hA 0 test ht hc).add h2).add h1
    simp only [zero_add] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa [pair, Matrix.cons_val_zero] using
      (horizontal_slice_identities f hf hphi test ht hc hy).1.symm
  · have hh := ((hA 1 test ht hc).sub h0).add h3
    simp only [sub_zero, zero_add] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa [pair, Matrix.cons_val_one, Matrix.cons_val_zero] using
      (horizontal_slice_identities f hf hphi test ht hc hy).2.symm

end KerRealEvenSixHorizontalBottom186

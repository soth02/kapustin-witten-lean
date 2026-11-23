import KerRealJoinObjects796
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealEvenSixCompactTestTransfer1226
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

def BottomTests (F : SpatialPoint → PairValue) : Prop :=
  ∀ (k : Fin 2) (test : (Fin 2 → ℝ) → ℝ),
    ContDiff ℝ (∞ : WithTop ℕ∞) test → HasCompactSupport test →
    Tendsto (fun y : ℝ => ∫ q, F ![q 0,q 1,y] k * test q)
      (nhdsWithin 0 (Ioi 0)) (nhds 0)

def CompactL2Zero (F : SpatialPoint → PairValue) : Prop :=
  ∀ K : Set (Fin 2 → ℝ), IsCompact K →
    Tendsto (fun y : ℝ => ∫ q in K, ‖F ![q 0,q 1,y]‖^2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0)

def CompactL2TestTransfer1224 : Prop :=
  ∀ (F : SpatialPoint → PairValue), PairSmooth F → CompactL2Zero F → BottomTests F

theorem slice_continuous (F : SpatialPoint → PairValue) (hF : PairSmooth F)
    {y : ℝ} (hy : 0 < y) : Continuous (fun q : Fin 2 → ℝ => F ![q 0,q 1,y]) := by
  have hi : Continuous (fun q : Fin 2 → ℝ => (![q 0,q 1,y] : SpatialPoint)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact hF.continuousOn.comp_continuous hi (fun q => by simpa [spatialH] using hy)

theorem slice_coordinate_continuous (F : SpatialPoint → PairValue) (hF : PairSmooth F)
    {y : ℝ} (hy : 0 < y) (k : Fin 2) :
    Continuous (fun q : Fin 2 → ℝ => F ![q 0,q 1,y] k) := by
  exact (continuous_apply k).comp ((PiLp.continuous_equiv 2 _).comp (slice_continuous F hF hy))

theorem scalar_cauchy_schwarz {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ q, ‖f q‖ * ‖g q‖ ∂μ) ≤
      Real.sqrt (∫ q, ‖f q‖^2 ∂μ) * Real.sqrt (∫ q, ‖g q‖^2 ∂μ) := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hh

theorem compact_pairing_bound (F : SpatialPoint → PairValue) (hF : PairSmooth F)
    (k : Fin 2) (test : (Fin 2 → ℝ) → ℝ) (ht : Continuous test)
    (hc : HasCompactSupport test) {y : ℝ} (hy : 0 < y) :
    ‖∫ q, F ![q 0,q 1,y] k * test q‖ ≤
      Real.sqrt (∫ q in tsupport test, ‖F ![q 0,q 1,y]‖^2) *
      Real.sqrt (∫ q in tsupport test, ‖test q‖^2) := by
  have hs := slice_continuous F hF hy
  have hsc := slice_coordinate_continuous F hF hy k
  have hprod : Integrable (fun q => F ![q 0,q 1,y] k * test q) :=
    (hsc.mul ht).integrable_of_hasCompactSupport hc.mul_left
  have hprodK : IntegrableOn (fun q => F ![q 0,q 1,y] k * test q) (tsupport test) :=
    hprod.integrableOn
  have hFsq : IntegrableOn (fun q => ‖F ![q 0,q 1,y]‖^2) (tsupport test) :=
    ContinuousOn.integrableOn_compact hc (hs.norm.pow 2).continuousOn
  have htsq : IntegrableOn (fun q => ‖test q‖^2) (tsupport test) :=
    ContinuousOn.integrableOn_compact hc (ht.norm.pow 2).continuousOn
  have hFm : MemLp (fun q => F ![q 0,q 1,y]) 2 (volume.restrict (tsupport test)) :=
    (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).2 hFsq
  have htm : MemLp test 2 (volume.restrict (tsupport test)) :=
    (memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).2 htsq
  have hm : IntegrableOn (fun q => ‖F ![q 0,q 1,y]‖ * ‖test q‖) (tsupport test) :=
    hFm.norm.integrable_mul htm.norm
  have hcs := scalar_cauchy_schwarz (volume.restrict (tsupport test))
    (fun q => ‖F ![q 0,q 1,y]‖) test hFm.norm htm
  simp only [norm_norm] at hcs
  have heq : (∫ q in tsupport test, F ![q 0,q 1,y] k * test q) =
      ∫ q, F ![q 0,q 1,y] k * test q := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    have htq : test q = 0 := by
      by_contra hn
      exact hq (subset_closure hn)
    simp [htq]
  rw [← heq]
  calc
    ‖∫ q in tsupport test, F ![q 0,q 1,y] k * test q‖ ≤
        ∫ q in tsupport test, ‖F ![q 0,q 1,y] k * test q‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ q in tsupport test, ‖F ![q 0,q 1,y]‖ * ‖test q‖ := by
      apply integral_mono_ae hprodK.norm hm
      exact Eventually.of_forall fun q => by
        simpa only [norm_mul] using
          mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (F ![q 0,q 1,y]) k)
            (norm_nonneg (test q))
    _ ≤ _ := hcs

theorem compact_l2_test_transfer1226 : CompactL2TestTransfer1224 := by
  intro F hF hzero k test ht hc
  have hlim := (hzero (tsupport test) hc).sqrt.mul_const
    (Real.sqrt (∫ q in tsupport test, ‖test q‖^2))
  simp only [Real.sqrt_zero, zero_mul] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact compact_pairing_bound F hF k test ht.continuous hc hy

end KerRealEvenSixCompactTestTransfer1226

import KerRealJoinObjects796
import KerRealStep5RowA3BottomTrace776
import KerRealStep5RowA3PrimitiveFubini776
import KerRealStep5RowA3ZeroVerticalConstant779
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealEvenSixReconstruction1161
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWRegularityImports KWE3HExt146 KWTargetApproximation

/-- The coordinate basis in the frozen source is the literal Euclidean unit vector. -/
theorem e_eq_single (t : Fin 2) (i : Fin 4) (k : Fin 3) :
    e t i k = EuclideanSpace.single (t, (i, k)) (1 : ℝ) := by
  ext s
  simp [e, EuclideanSpace.single_apply]

theorem co_two_two (f : Field) (z : SpatialPoint) :
    co 2 2 f z = f z (0, (3, 0)) := by
  simp [co, sectorBasis, a, e_eq_single, EuclideanSpace.inner_single_right]

theorem co_two_three (f : Field) (z : SpatialPoint) :
    co 2 3 f z = f z (1, (0, 0)) := by
  simp [co, sectorBasis, b, e_eq_single, EuclideanSpace.inner_single_right]

theorem proj_two_two (f : Field) (z : SpatialPoint) :
    sliceCoefficient (decode (proj 2 f)) z (0, (3, 0)) = co 2 2 f z := by
  simp [sliceCoefficient, decode, proj, projValue, co, sectorBasis,
    a, b, rt, e_eq_single, EuclideanSpace.single_apply, EuclideanSpace.inner_single_right]

theorem proj_two_three (f : Field) (z : SpatialPoint) :
    sliceCoefficient (decode (proj 2 f)) z (1, (0, 0)) = co 2 3 f z := by
  simp [sliceCoefficient, decode, proj, projValue, co, sectorBasis,
    a, b, rt, e_eq_single, EuclideanSpace.single_apply, EuclideanSpace.inner_single_right]

theorem co_smooth (s : Fin 5) (k : ℕ) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (co s k f) spatialH :=
  hf.inner ℝ contDiffOn_const

theorem projection_sum_smooth (L : List FieldValue) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z => (L.map (fun v => (@inner ℝ FieldValue _ (f z) v) • v)).sum) spatialH := by
  induction L with
  | nil => simpa using (contDiffOn_const : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun _ : SpatialPoint => (0 : FieldValue)) spatialH)
  | cons v L ih =>
    simpa only [List.map_cons, List.sum_cons] using
      ((hf.inner ℝ contDiffOn_const).smul contDiffOn_const).add ih

theorem proj_smooth (s : Fin 5) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (proj s f) spatialH :=
  projection_sum_smooth (sectorBasis s) f hf

theorem decode_smooth (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue (decode f)) spatialH := by
  have hc := (contDiffOn_piLp (p := (2 : ENNReal))).mp hf
  exact (contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun k => hc (0, (i, k))))).prodMk
    (contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun k => hc (1, (i, k)))))

/-- This is still almost every horizontal fibre, with one exceptional set for all positive heights. -/
theorem selected_fibres_integrable (hp : PrimitiveFubini) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure) :
    ∀ᵐ q : (Fin 2 → ℝ), ∀ y : ℝ, 0 < y →
      IntervalIntegrable (fun s => co 2 3 f ![q 0, q 1, s]) volume 0 y ∧
      IntervalIntegrable (fun s => co 2 2 f ![q 0, q 1, s]) volume 0 y := by
  have hv := decode_smooth (proj 2 f) (proj_smooth 2 f hf)
  filter_upwards [hp (decode (proj 2 f)) (1, (0, 0)) hv hE,
    hp (decode (proj 2 f)) (0, (3, 0)) hv hE] with q hD hC
  intro y hy
  exact ⟨by simpa only [proj_two_three] using hD y hy,
    by simpa only [proj_two_two] using hC y hy⟩

theorem pair_decomposition (v : PairValue) :
    v 0 • pair 1 0 + v 1 • pair 0 1 = v := by
  ext k
  fin_cases k <;> simp [pair]

theorem pair_intervalIntegrable (D C : ℝ → ℝ) (y : ℝ)
    (hD : IntervalIntegrable D volume 0 y) (hC : IntervalIntegrable C volume 0 y) :
    IntervalIntegrable (fun s => pair (D s) (C s)) volume 0 y := by
  have he : (fun s => pair (D s) (C s)) =
      (fun s => D s • pair 1 0 + C s • pair 0 1) := by
    funext s
    exact (pair_decomposition (pair (D s) (C s))).symm
  rw [he]
  exact ⟨(hD.1.smul_const (pair 1 0)).add (hC.1.smul_const (pair 0 1)),
    (hD.2.smul_const (pair 1 0)).add (hC.2.smul_const (pair 0 1))⟩

theorem update_two_eq_liftHeight (z : SpatialPoint) (s : ℝ) :
    Function.update z 2 s = liftHeight z s := by
  ext i
  fin_cases i <;> rfl

theorem liftHeight_self (z : SpatialPoint) : liftHeight z (z 2) = z := by
  rw [← update_two_eq_liftHeight, Function.update_eq_self]

theorem pairDerivative_of_hasDerivAt_liftHeight (F : SpatialPoint → PairValue)
    (z : SpatialPoint) (v : PairValue)
    (h : HasDerivAt (fun t => F (liftHeight z t)) v (z 2)) :
    pairDerivative F 2 z = v := by
  ext k
  have hk := (EuclideanSpace.proj k : PairValue →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (z 2) h
  change deriv (fun t => F (Function.update z 2 t) k) (z 2) = v k
  simpa only [update_two_eq_liftHeight] using hk.deriv

/-- Fibrewise FTC at a positive height. The integrability clause is explicit, never inferred from a.e. at a prescribed fibre. -/
theorem primitive_vertical_at (E : SpatialPoint → PairValue)
    (hE : ContinuousOn E spatialH) (z : SpatialPoint) (hz : z ∈ spatialH)
    (hi : IntervalIntegrable (fun s => E (liftHeight z s)) volume 0 (z 2)) :
    pairDerivative (primitive E) 2 z = E z := by
  have hl : Continuous (liftHeight z) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun _ : ℝ => z 0)
      exact continuous_const
    · change Continuous (fun _ : ℝ => z 1)
      exact continuous_const
    · change Continuous (fun s : ℝ => s)
      exact continuous_id
  have hc : ContinuousOn (fun s => E (liftHeight z s)) (Ioi 0) :=
    hE.comp hl.continuousOn (fun s hs => hs)
  have hm : StronglyMeasurableAtFilter (fun s => E (liftHeight z s)) (𝓝 (z 2)) :=
    ⟨Ioi 0, isOpen_Ioi.mem_nhds hz, hc.aestronglyMeasurable measurableSet_Ioi⟩
  have hd := intervalIntegral.integral_hasDerivAt_right hi hm
    (hc.continuousAt (isOpen_Ioi.mem_nhds hz))
  rw [liftHeight_self] at hd
  exact pairDerivative_of_hasDerivAt_liftHeight (primitive E) z (E z) hd

theorem primitive_input_smooth (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    PairSmooth (fun z => pair (co 2 3 f z) (co 2 2 f z)) := by
  have hd := ((co_smooth 2 3 f hf).smul
    (contDiffOn_const : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun _ : SpatialPoint => pair 1 0) spatialH)).add
    ((co_smooth 2 2 f hf).smul
      (contDiffOn_const : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun _ : SpatialPoint => pair 0 1) spatialH))
  exact hd.congr (fun z _ => (pair_decomposition (pair (co 2 3 f z) (co 2 2 f z))).symm)

/-- The two vertical reconstruction identities on almost every horizontal fibre,
with no datum, kernel, unweighted L2, or extra analytic hypothesis. -/
theorem phi_vertical_ae (hp : PrimitiveFubini) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure) :
    ∀ᵐ q : (Fin 2 → ℝ), ∀ y : ℝ, 0 < y →
      pairDerivative (phi f) 2 ![q 0, q 1, y] =
        pair (co 2 3 f ![q 0, q 1, y]) (co 2 2 f ![q 0, q 1, y]) := by
  filter_upwards [selected_fibres_integrable hp f hf hE] with q hq
  intro y hy
  have hi := pair_intervalIntegrable
    (fun s => co 2 3 f ![q 0, q 1, s]) (fun s => co 2 2 f ![q 0, q 1, s])
    y (hq y hy).1 (hq y hy).2
  exact primitive_vertical_at _ (primitive_input_smooth f hf).continuousOn
    ![q 0, q 1, y] hy hi

/-- The literal lower primitive is exactly zero at height zero, regardless of endpoint field values. -/
theorem phi_bottom (f : Field) (q : Fin 2 → ℝ) : phi f ![q 0, q 1, 0] = 0 := by
  simp [phi, primitive]

end KerRealEvenSixReconstruction1161

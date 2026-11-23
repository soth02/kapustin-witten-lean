import KerRealJoinObjects796
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealEvenSixFieldPairTraces1229
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace

def CompactL2Zero (F : SpatialPoint → PairValue) : Prop :=
  ∀ K : Set (Fin 2 → ℝ), IsCompact K →
    Tendsto (fun y : ℝ => ∫ q in K, ‖F ![q 0,q 1,y]‖^2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0)

def FieldPairTraces1224 : Prop :=
  ∀ (hb : BottomTrace) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure),
    CompactL2Zero (fun z => pair (co 2 0 f z) (co 2 1 f z)) ∧
    CompactL2Zero (fun z => pair (co 2 4 f z) (co 2 5 f z))

theorem projection_smooth (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (proj 2 f) spatialH := by
  unfold proj projValue sectorBasis
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h (v : FieldValue) : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z => inner (f z) v • v) spatialH :=
    (hf.inner ℝ contDiffOn_const).smul contDiffOn_const
  exact (h _).add ((h _).add ((h _).add ((h _).add ((h _).add ((h _).add contDiffOn_const)))))

theorem decode_smooth_direct (g : Field)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue (decode g)) spatialH := by
  apply ContDiffOn.prodMk
  · apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro k
    exact (contDiffOn_piLp 2).mp hg (0, (i, k))
  · apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro k
    exact (contDiffOn_piLp 2).mp hg (1, (i, k))

theorem value_decode_direct (g : Field) : value (decode g) = g := by
  funext z
  ext i
  rcases i with ⟨t, i, k⟩
  fin_cases t <;> simp [value, decode, sliceCoefficient]

theorem projected_a10 (f : Field) (z : SpatialPoint) :
    proj 2 f z (0, (1, 0)) = co 2 0 f z := by
  norm_num [proj, projValue, co, sectorBasis, rt, a, b, e, Prod.mk.injEq]
  simp only [show (1 : Fin 4) ≠ 2 from by decide, show (1 : Fin 4) ≠ 3 from by decide, ↓reduceIte, add_zero]

theorem projected_a20 (f : Field) (z : SpatialPoint) :
    proj 2 f z (0, (2, 0)) = co 2 1 f z := by
  norm_num [proj, projValue, co, sectorBasis, rt, a, b, e, Prod.mk.injEq]
  simp only [show (2 : Fin 4) ≠ 1 from by decide, show (2 : Fin 4) ≠ 3 from by decide, ↓reduceIte, add_zero, zero_add]

theorem projected_b11 (f : Field) (z : SpatialPoint) :
    proj 2 f z (1, (1, 1)) = (Real.sqrt 2)⁻¹ * co 2 4 f z := by
  norm_num [proj, projValue, co, sectorBasis, rt, a, b, e, Prod.mk.injEq]
  simp only [show (1 : KWRegularityImports.Slot) ≠ (0, (1, 0)) from by decide,
    show (1 : KWRegularityImports.Slot) ≠ (0, (2, 0)) from by decide,
    show (1 : KWRegularityImports.Slot) ≠ (0, (3, 0)) from by decide,
    show (1 : KWRegularityImports.Slot) ≠ (1, (0, 0)) from by decide,
    show (1 : KWRegularityImports.Slot) ≠ (1, (0 : Fin 4 × Fin 3)) from by decide,
    show (1 : KWRegularityImports.Slot) ≠ (1, (2, 2)) from by decide,
    show (1 : KWRegularityImports.Slot) ≠ (1, (1, 2)) from by decide,
    show (1 : KWRegularityImports.Slot) ≠ (1, (2, 1)) from by decide,
    ↓reduceIte, add_zero, zero_add]
  ring

theorem projected_b12 (f : Field) (z : SpatialPoint) :
    proj 2 f z (1, (1, 2)) = (Real.sqrt 2)⁻¹ * co 2 5 f z := by
  norm_num [proj, projValue, co, sectorBasis, rt, a, b, e, Prod.mk.injEq]
  simp only [show (2 : Fin 3) ≠ 1 from by decide,
    show (1 : Fin 4) ≠ 2 from by decide, ↓reduceIte, and_false, false_and, add_zero, zero_add, sub_zero]
  ring

theorem pair_norm_sq (x y : ℝ) : ‖pair x y‖^2 = x^2+y^2 := by
  simp [PiLp.norm_sq_eq_of_L2, pair, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem coordinate_sq_le (x : FieldValue) (i : KWRegularityImports.Slot) :
    (x i)^2 ≤ ‖x‖^2 := by
  have h := PiLp.norm_apply_le x i
  simpa only [Real.norm_eq_abs, sq_abs] using
    (sq_le_sq₀ (norm_nonneg (x i)) (norm_nonneg x)).mpr h

theorem both_pair_bounds (f : Field) (z : SpatialPoint) :
    ‖pair (co 2 0 f z) (co 2 1 f z)‖^2 ≤ 4*‖value (decode (proj 2 f)) z‖^2 ∧
    ‖pair (co 2 4 f z) (co 2 5 f z)‖^2 ≤ 4*‖value (decode (proj 2 f)) z‖^2 := by
  rw [value_decode_direct]
  have h0 := coordinate_sq_le (proj 2 f z) (0, (1, 0))
  have h1 := coordinate_sq_le (proj 2 f z) (0, (2, 0))
  rw [projected_a10] at h0
  rw [projected_a20] at h1
  have h4 := coordinate_sq_le (proj 2 f z) (1, (1, 1))
  have h5 := coordinate_sq_le (proj 2 f z) (1, (1, 2))
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have e4 : co 2 4 f z = Real.sqrt 2 * proj 2 f z (1, (1, 1)) := by
    rw [projected_b11]
    field_simp
  have e5 : co 2 5 f z = Real.sqrt 2 * proj 2 f z (1, (1, 2)) := by
    rw [projected_b12]
    field_simp
  constructor
  · rw [pair_norm_sq]
    nlinarith [sq_nonneg ‖proj 2 f z‖]
  · rw [pair_norm_sq, e4, e5, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

theorem pair_smooth_direct (x y : SpatialPoint → ℝ)
    (hx : ContDiffOn ℝ (∞ : WithTop ℕ∞) x spatialH)
    (hy : ContDiffOn ℝ (∞ : WithTop ℕ∞) y spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => pair (x z) (y z)) spatialH := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  fin_cases i
  · simpa [pair] using hx
  · simpa [pair] using hy

theorem compact_trace_transfer (F : SpatialPoint → PairValue) (G : Field)
    (hF : ContDiffOn ℝ (∞ : WithTop ℕ∞) F spatialH)
    (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH)
    (hbound : ∀ z, ‖F z‖^2 ≤ 4*‖G z‖^2)
    (htrace : ∀ K : Set (Fin 2 → ℝ), IsCompact K →
      Tendsto (fun y : ℝ => ∫ q in K, ‖G ![q 0,q 1,y]‖^2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0)) : CompactL2Zero F := by
  intro K hK
  have hu := (htrace K hK).const_mul 4
  simp only [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Filter.Eventually.of_forall (fun y => integral_nonneg (fun q => sq_nonneg _))
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hc : Continuous (fun q : Fin 2 → ℝ => ![q 0,q 1,y]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · simpa using (continuous_apply (0 : Fin 2))
      · simpa using (continuous_apply (1 : Fin 2))
      · simpa using (continuous_const : Continuous (fun _ : Fin 2 → ℝ => y))
    have hmap : MapsTo (fun q : Fin 2 → ℝ => ![q 0,q 1,y]) K spatialH := by
      intro q hq
      simpa [spatialH] using hy
    have hiF : IntegrableOn (fun q : Fin 2 → ℝ => ‖F ![q 0,q 1,y]‖^2) K :=
      ((hF.continuousOn.comp hc.continuousOn hmap).norm.pow 2).integrableOn_compact hK
    have hiG : IntegrableOn (fun q : Fin 2 → ℝ => ‖G ![q 0,q 1,y]‖^2) K :=
      ((hG.continuousOn.comp hc.continuousOn hmap).norm.pow 2).integrableOn_compact hK
    have hi := integral_mono hiF (hiG.const_mul 4) (fun q => hbound ![q 0,q 1,y])
    simpa only [integral_const_mul] using hi

theorem field_pair_traces1229 : FieldPairTraces1224 := by
  intro hb f hf hE
  have hproj := projection_smooth f hf
  have ht := hb (decode (proj 2 f)) (decode_smooth_direct _ hproj) hE
  rw [value_decode_direct] at ht
  have hc (k : ℕ) : ContDiffOn ℝ (∞ : WithTop ℕ∞) (co 2 k f) spatialH :=
    hf.inner ℝ contDiffOn_const
  constructor
  · apply compact_trace_transfer _ (proj 2 f) (pair_smooth_direct _ _ (hc 0) (hc 1)) hproj
    · intro z
      simpa only [value_decode_direct] using (both_pair_bounds f z).1
    · exact ht
  · apply compact_trace_transfer _ (proj 2 f) (pair_smooth_direct _ _ (hc 4) (hc 5)) hproj
    · intro z
      simpa only [value_decode_direct] using (both_pair_bounds f z).2
    · exact ht

end KerRealEvenSixFieldPairTraces1229

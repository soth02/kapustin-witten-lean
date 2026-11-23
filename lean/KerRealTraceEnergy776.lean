import AnalyticShapes713
import KerRealStep5A5Completion754

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWRegularityImports KWCSliceJets KWSequential713
open KerRealStep5A5Completion754
open scoped ContDiff ENNReal Topology
namespace KerRealTraceEnergy776

theorem field_slot_energy_le (A : SliceField) (z : SpatialPoint)
    (i : Fin 4) (k : Fin 3) (j : Fin 3) :
    (A z i k / z 2)^2 + (spatialCoordDeriv (fun q => A q i k) z j)^2 ≤
      fieldSpatialDensity A z := by
  have hj : (spatialCoordDeriv (fun q => A q i k) z j)^2 ≤
      ∑ a : Fin 3, (spatialCoordDeriv (fun q => A q i k) z a)^2 :=
    Finset.single_le_sum (fun a _ => sq_nonneg _) (Finset.mem_univ j)
  have hk : (∑ a : Fin 3, (spatialCoordDeriv (fun q => A q i k) z a)^2) +
      (A z i k / z 2)^2 ≤
      ∑ b : Fin 3, ((∑ a : Fin 3, (spatialCoordDeriv (fun q => A q i b) z a)^2) +
        (A z i b / z 2)^2) :=
    Finset.single_le_sum (f := fun b : Fin 3 =>
      (∑ a : Fin 3, (spatialCoordDeriv (fun q => A q i b) z a)^2) +
        (A z i b / z 2)^2) (fun b _ => by positivity) (Finset.mem_univ k)
  have hi : (∑ b : Fin 3, ((∑ a : Fin 3, (spatialCoordDeriv (fun q => A q i b) z a)^2) +
        (A z i b / z 2)^2)) ≤ fieldSpatialDensity A z :=
    Finset.single_le_sum (f := fun a : Fin 4 =>
      ∑ b : Fin 3, ((∑ j : Fin 3, (spatialCoordDeriv (fun q => A q a b) z j)^2) +
        (A z a b / z 2)^2)) (fun a _ => by positivity) (Finset.mem_univ i)
  linarith

theorem slot_energy_le (v : SliceCorrection) (z : SpatialPoint) (i : Slot) (j : Fin 3) :
    (sliceCoefficient v z i / z 2)^2 +
      (spatialCoordDeriv (fun q => sliceCoefficient v q i) z j)^2 ≤ spatialDensity v z := by
  have hA := field_slot_energy_le v.1 z i.2.1 i.2.2 j
  have hB := field_slot_energy_le v.2 z i.2.1 i.2.2 j
  have hnA : 0 ≤ fieldSpatialDensity v.1 z := by unfold fieldSpatialDensity; positivity
  have hnB : 0 ≤ fieldSpatialDensity v.2 z := by unfold fieldSpatialDensity; positivity
  unfold sliceCoefficient
  split_ifs <;> unfold spatialDensity <;> linarith

theorem coefficient_smooth (v : SliceCorrection)
    (hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH) (i : Slot) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => sliceCoefficient v z i) spatialH := by
  by_cases hi : i.1 = 0
  · simpa only [sliceCoefficient, if_pos hi] using
      (contDiffOn_pi.mp ((contDiffOn_pi.mp hv.fst) i.2.1)) i.2.2
  · simpa only [sliceCoefficient, if_neg hi] using
      (contDiffOn_pi.mp ((contDiffOn_pi.mp hv.snd) i.2.1)) i.2.2

theorem height_curve_smooth (q : Fin 2 → ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : ℝ => (![q 0,q 1,y] : SpatialPoint)) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : ℝ => q 0)
    exact contDiff_const
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : ℝ => q 1)
    exact contDiff_const
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : ℝ => y)
    exact contDiff_id

theorem fibre_smooth (v : SliceCorrection)
    (hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH)
    (i : Slot) (q : Fin 2 → ℝ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun y : ℝ => sliceCoefficient v ![q 0,q 1,y] i) (Ioi 0) := by
  exact (coefficient_smooth v hv i).comp (height_curve_smooth q).contDiffOn
    (fun y hy => by simpa [spatialH] using hy)

theorem fibre_deriv (v : SliceCorrection) (i : Slot) (q : Fin 2 → ℝ) (y : ℝ) :
    deriv (fun t : ℝ => sliceCoefficient v ![q 0,q 1,t] i) y =
      spatialCoordDeriv (fun z => sliceCoefficient v z i) ![q 0,q 1,y] 2 := by
  unfold spatialCoordDeriv
  congr 1
  funext t
  congr 1
  ext j
  fin_cases j <;> simp

/-- Fubini applied to the actual full spatial energy, not an additional row hypothesis. -/
theorem fibre_energy (v : SliceCorrection)
    (he : Integrable (fun z => spatialDensity v z) spatialMeasure) :
    (∀ᵐ q : Horizontal, Integrable (fun y => spatialDensity v ![q 0,q 1,y]) rayMeasure) ∧
    Integrable (fun q : Horizontal => ∫ y, spatialDensity v ![q 0,q 1,y] ∂rayMeasure) := by
  have hp := (spatial_measurePreserving.integrable_comp_emb
    spatialEquiv.symm.measurableEmbedding).2 he
  simpa only [Function.comp_def, spatialEquiv_symm, insertHeight] using
    And.intro ((integrable_prod_iff hp.aestronglyMeasurable).1 hp).1 hp.integral_prod_left

end KerRealTraceEnergy776

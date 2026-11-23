import KerRealOddFourCurrent902
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
noncomputable section
namespace KerRealProjectedHardy916
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open MeasureTheory
open scoped ContDiff ENNReal Topology RealInnerProductSpace

abbrev Four916 := EuclideanSpace ℝ (Fin 4)
noncomputable def coeff916 (f : Field) (z : SpatialPoint) : Four916 :=
  (WithLp.equiv 2 _).symm (fun k => co 3 k.val f z)

theorem coeff_norm_sq916 (f : Field) (z : SpatialPoint) :
    ‖coeff916 f z‖^2 = ‖proj 3 f z‖^2 := by
  rw [KerRealOddFourCurrent902.proj3_norm_sq]
  simp [coeff916, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ,
    Real.norm_eq_abs, sq_abs]
  ring

/-- This identity includes height zero, using Lean's totalized division. -/
theorem field_hardy_slots916 (g : Field) (z : SpatialPoint) :
    ‖g z‖^2 / (z 2)^2 =
      (∑ i : Fin 4, ∑ k : Fin 3, (g z (0, (i, k)) / z 2)^2) +
      (∑ i : Fin 4, ∑ k : Fin 3, (g z (1, (i, k)) / z 2)^2) := by
  simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs, Finset.sum_div, div_pow, add_div]

/-- Only nonnegative derivative squares are discarded. No field equation is used. -/
theorem field_hardy_le_density916 (g : Field) (z : SpatialPoint) :
    ‖g z‖^2 / (z 2)^2 ≤ KWA3SliceEnergy.spatialDensity (decode g) z := by
  rw [field_hardy_slots916]
  unfold KWA3SliceEnergy.spatialDensity KWA3SliceEnergy.fieldSpatialDensity decode
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro k _
    have hn : 0 ≤ ∑ axis : Fin 3,
        (spatialCoordDeriv (fun q => g q (0, (i, k))) z axis)^2 := by positivity
    exact le_add_of_nonneg_left hn
  · apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro k _
    have hn : 0 ≤ ∑ axis : Fin 3,
        (spatialCoordDeriv (fun q => g q (1, (i, k))) z axis)^2 := by positivity
    exact le_add_of_nonneg_left hn

theorem coeff_smooth916 (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (coeff916 f) spatialH := by
  apply (contDiffOn_piLp 2).mpr
  intro k
  exact KerRealOddFourCurrent902.co_smooth 3 k.val f hf

theorem hardy_continuousOn916 (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    ContinuousOn (fun z => ‖coeff916 f z‖^2 / (z 2)^2) spatialH := by
  apply ((coeff_smooth916 f hf).continuousOn.norm.pow 2).div
    ((continuous_apply 2).continuousOn.pow 2)
  intro z hz
  exact pow_ne_zero 2 (ne_of_gt hz)

theorem projected_hardy916 (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure) :
    Integrable (fun z => ‖coeff916 f z‖^2 / (z 2)^2) spatialMeasure := by
  have hm : MeasurableSet spatialH :=
    (isOpen_lt continuous_const (continuous_apply 2)).measurableSet
  apply hE.mono' ((hardy_continuousOn916 f hf).aestronglyMeasurable hm)
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),
    coeff_norm_sq916]
  exact field_hardy_le_density916 (proj 3 f) z

end KerRealProjectedHardy916

import CBoxAverageAssembly

noncomputable section
set_option maxHeartbeats 2000000
namespace KWCBoxPoincare
open MeasureTheory Set Function Filter
open KWCBoxGrid KWCCellAverage KWA3StaticSlices KWCCoordIntegrability KWCCoordinateBox KWCBoxAverageAssembly
open scoped ContDiff ENNReal Topology

theorem integral_square_three (a b : SpatialPoint) {u v w : SpatialPoint → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    (∫ z in box a b, (u z+v z+w z)^2) ≤
      3*((∫ z in box a b, (u z)^2)+(∫ z in box a b, (v z)^2)+(∫ z in box a b, (w z)^2)) := by
  have iu := integrableOn_box_of_continuous (hu.pow 2) a b
  have iv := integrableOn_box_of_continuous (hv.pow 2) a b
  have iw := integrableOn_box_of_continuous (hw.pow 2) a b
  calc (∫ z in box a b, (u z+v z+w z)^2)
      ≤ ∫ z in box a b, 3*((u z)^2+(v z)^2+(w z)^2) := by
        apply integral_mono (integrableOn_box_of_continuous (((hu.add hv).add hw).pow 2) a b)
          (((iu.add iv).add iw).const_mul 3)
        intro z
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (u z-v z), sq_nonneg (u z-w z), sq_nonneg (v z-w z)]
    _ = _ := by
      have iuv : IntegrableOn (fun z => (u z)^2+(v z)^2) (box a b) volume := iu.add iv
      rw [integral_const_mul, integral_add iuv iw, integral_add iu iv]

/-- Actual three-dimensional box inequality, with the originally requested
constant and derivative. Compact support is not needed on a bounded box. -/
theorem box_poincare (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (a b : SpatialPoint) (h : ℝ) (hab : ∀ j, a j < b j) (hside : ∀ j, b j-a j ≤ h) :
    (∫ z in box a b, (f z-boxAverage f a b)^2) ≤
      3*h^2 * ∑ j : Fin 3, ∫ z in box a b, (spatialCoordDeriv f z j)^2 := by
  let u := fun z => f z-avg 0 a b f z
  let v := avg 0 a b (fun z => f z-avg 1 a b f z)
  let w := avg 0 a b (avg 1 a b (fun z => f z-avg 2 a b f z))
  have hu : Continuous u := hf.continuous.sub (continuous_avg 0 a b hf.continuous)
  have hv : Continuous v := continuous_avg 0 a b (hf.continuous.sub (continuous_avg 1 a b hf.continuous))
  have hw : Continuous w := continuous_avg 0 a b (continuous_avg 1 a b (hf.continuous.sub (continuous_avg 2 a b hf.continuous)))
  have ht : (∫ z in box a b, (f z-boxAverage f a b)^2) ≤
      3*((∫ z in box a b, (u z)^2)+(∫ z in box a b, (v z)^2)+(∫ z in box a b, (w z)^2)) := by
    have he : (fun z => (f z-boxAverage f a b)^2) = (fun z => (u z+v z+w z)^2) := by
      funext z
      rw [← total_eq_boxAverage a b hab hf.continuous z, telescoping a b hf.continuous z]
    rw [he]
    exact integral_square_three a b hu hv hw
  have h0 := coordinate_estimate 0 a b hab hf
  have h1 := (contraction 0 a b hab (hf.continuous.sub (continuous_avg 1 a b hf.continuous))).trans
    (coordinate_estimate 1 a b hab hf)
  have h2 := (contraction 0 a b hab (continuous_avg 1 a b (hf.continuous.sub (continuous_avg 2 a b hf.continuous)))).trans
    ((contraction 1 a b hab (hf.continuous.sub (continuous_avg 2 a b hf.continuous))).trans
      (coordinate_estimate 2 a b hab hf))
  let D : Fin 3 → ℝ := fun j => ∫ z in box a b, (spatialCoordDeriv f z j)^2
  have hcoef : ∀ j, (b j-a j)^2 * D j ≤ h^2 * D j := by
    intro j
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_pos.mpr (hab j)).le (hside j) 2)
      (integral_nonneg (fun z => sq_nonneg _))
  have huB : (∫ z in box a b, (u z)^2) ≤ h^2 * D 0 := h0.trans (hcoef 0)
  have hvB : (∫ z in box a b, (v z)^2) ≤ h^2 * D 1 := h1.trans (hcoef 1)
  have hwB : (∫ z in box a b, (w z)^2) ≤ h^2 * D 2 := h2.trans (hcoef 2)
  have hs : (∑ j : Fin 3, D j) = D 0+D 1+D 2 := by simp [Fin.sum_univ_succ, add_assoc]
  change _ ≤ 3*h^2 * ∑ j : Fin 3, D j
  rw [hs]
  nlinarith [ht,huB,hvB,hwB]

/-- Discharges the literal predicate consumed by the existing compactness proof. -/
theorem boxCellAverageBound : BoxCellAverageBound := by
  intro f hf _hc a b h hab hside
  exact box_poincare f hf a b h hab hside

end KWCBoxPoincare

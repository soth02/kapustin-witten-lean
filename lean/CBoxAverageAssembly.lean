import CCoordinateBox

noncomputable section
set_option maxHeartbeats 2000000
namespace KWCBoxAverageAssembly
open MeasureTheory Set Function Filter
open KWCBoxGrid KWCCellAverage KWA3StaticSlices KWCBoxFubini KWCCoordIntegrability KWCCoordinateBox
open scoped ContDiff ENNReal Topology

theorem avg_sub (i : Fin 3) (a b : SpatialPoint) {f g : SpatialPoint → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    avg i a b (fun z => f z-g z) = fun z => avg i a b f z - avg i a b g z := by
  funext z
  have ht : Continuous (fun t : ℝ => update z i t) := continuous_const.update i continuous_id
  have hfi := KWCIntervalPoincare.intOn _ (hf.comp ht)
    (Ico_subset_Icc_self (a := a i) (b := b i))
  have hgi := KWCIntervalPoincare.intOn _ (hg.comp ht)
    (Ico_subset_Icc_self (a := a i) (b := b i))
  unfold avg
  simp only [Function.comp_def] at hfi hgi
  dsimp only
  rw [integral_sub hfi hgi, mul_sub]

theorem integral_avg (i : Fin 3) (a b : SpatialPoint) (hab : ∀ j, a j < b j)
    {f : SpatialPoint → ℝ} (hf : Continuous f) :
    (∫ z in box a b, avg i a b f z) = ∫ z in box a b, f z := by
  rw [integral_box i a b (box_integrable_of_continuous (continuous_avg i a b hf) a b),
    integral_box i a b (box_integrable_of_continuous hf a b)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [avg_ins, edgeMeasure, setIntegral_const, Measure.real, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_pos.mpr (hab i)).le, smul_eq_mul]
  field_simp [ne_of_gt (sub_pos.mpr (hab i))]

theorem avg_preserves_invariance (i j : Fin 3) (a b : SpatialPoint) (f : SpatialPoint → ℝ)
    (h : ∀ z t, f (update z j t) = f z) :
    ∀ z t, avg i a b f (update z j t) = avg i a b f z := by
  intro z t
  by_cases hij : j = i
  · subst j; exact avg_update i a b f z t
  · unfold avg
    congr 1
    apply setIntegral_congr_fun measurableSet_Ico
    intro s _
    change f (update (update z j t) i s) = f (update z i s)
    rw [update_comm hij t s z, h]

def total (a b : SpatialPoint) (f : SpatialPoint → ℝ) : SpatialPoint → ℝ :=
  avg 0 a b (avg 1 a b (avg 2 a b f))

theorem continuous_total (a b : SpatialPoint) {f : SpatialPoint → ℝ} (hf : Continuous f) :
    Continuous (total a b f) := continuous_avg 0 a b (continuous_avg 1 a b (continuous_avg 2 a b hf))

theorem total_update (a b : SpatialPoint) (f : SpatialPoint → ℝ) :
    ∀ (i : Fin 3) z t, total a b f (update z i t) = total a b f z := by
  intro i
  fin_cases i
  · exact avg_update 0 a b _
  · exact avg_preserves_invariance 0 1 a b _ (avg_update 1 a b _)
  · exact avg_preserves_invariance 0 2 a b _
      (avg_preserves_invariance 1 2 a b _ (avg_update 2 a b _))

theorem total_constant (a b : SpatialPoint) (f : SpatialPoint → ℝ) (z : SpatialPoint) :
    total a b f z = total a b f 0 := by
  have hz : update (update (update z (0 : Fin 3) 0) 1 0) 2 0 = 0 := by
    funext j; fin_cases j <;> simp
  calc total a b f z = total a b f (update z 0 0) := (total_update a b f 0 z 0).symm
    _ = total a b f (update (update z 0 0) 1 0) := (total_update a b f 1 _ 0).symm
    _ = total a b f (update (update (update z 0 0) 1 0) 2 0) := (total_update a b f 2 _ 0).symm
    _ = total a b f 0 := congrArg _ hz

theorem integral_total (a b : SpatialPoint) (hab : ∀ j, a j < b j)
    {f : SpatialPoint → ℝ} (hf : Continuous f) :
    (∫ z in box a b, total a b f z) = ∫ z in box a b, f z := by
  unfold total
  rw [integral_avg 0 a b hab (continuous_avg 1 a b (continuous_avg 2 a b hf)),
    integral_avg 1 a b hab (continuous_avg 2 a b hf), integral_avg 2 a b hab hf]

theorem total_eq_boxAverage (a b : SpatialPoint) (hab : ∀ j, a j < b j)
    {f : SpatialPoint → ℝ} (hf : Continuous f) (z : SpatialPoint) :
    total a b f z = boxAverage f a b := by
  have hv : boxVol a b ≠ 0 := ne_of_gt (boxVol_pos hab)
  have hc : (∫ z in box a b, total a b f z) = boxVol a b * total a b f 0 := by
    rw [show (fun z => total a b f z) = (fun _ : SpatialPoint => total a b f 0) from funext (total_constant a b f)]
    rw [setIntegral_const]
    rw [boxVol_eq_volume (fun j => (hab j).le)]
    rfl
  rw [total_constant a b f z]
  unfold boxAverage
  rw [← integral_total a b hab hf, hc]
  field_simp

theorem telescoping (a b : SpatialPoint) {f : SpatialPoint → ℝ} (hf : Continuous f)
    (z : SpatialPoint) :
    f z-total a b f z =
      (f z-avg 0 a b f z) + avg 0 a b (fun x => f x-avg 1 a b f x) z +
        avg 0 a b (avg 1 a b (fun x => f x-avg 2 a b f x)) z := by
  rw [avg_sub 0 a b hf (continuous_avg 1 a b hf),
    avg_sub 1 a b hf (continuous_avg 2 a b hf),
    avg_sub 0 a b (continuous_avg 1 a b hf) (continuous_avg 1 a b (continuous_avg 2 a b hf))]
  unfold total
  ring

end KWCBoxAverageAssembly

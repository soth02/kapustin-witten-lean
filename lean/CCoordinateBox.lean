import CCoordContraction

noncomputable section
set_option maxHeartbeats 2000000
namespace KWCCoordinateBox
open MeasureTheory Set Function Filter
open KWCBoxGrid KWCCellAverage KWA3StaticSlices KWCBoxFubini KWCCoordIntegrability KWCCoordContraction
open scoped ContDiff ENNReal Topology

def avg (i : Fin 3) (a b : SpatialPoint) (f : SpatialPoint → ℝ) (z : SpatialPoint) : ℝ :=
  (b i-a i)⁻¹ * ∫ t in Ico (a i) (b i), f (update z i t)

def ins (i : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) : SpatialPoint := Fin.insertNth i t y
abbrev split (i : Fin 3) : SpatialPoint ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
def rest (i : Fin 3) (a b : SpatialPoint) : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun j => edgeMeasure a b (i.succAbove j))
instance (i : Fin 3) (a b : SpatialPoint) : SigmaFinite (rest i a b) := by
  unfold rest; infer_instance

theorem update_ins (i : Fin 3) (t s : ℝ) (y : Fin 2 → ℝ) :
    update (ins i s y) i t = ins i t y := Fin.update_insertNth (α := fun _ : Fin 3 => ℝ) i s t y

theorem continuous_ins (i : Fin 3) (y : Fin 2 → ℝ) : Continuous (fun t => ins i t y) := by
  have he : (fun t => ins i t y) = (fun t => update (ins i 0 y) i t) := by
    funext t; exact (update_ins i t 0 y).symm
  rw [he]
  exact continuous_const.update i continuous_id

theorem continuous_avg (i : Fin 3) (a b : SpatialPoint) {f : SpatialPoint → ℝ}
    (hf : Continuous f) : Continuous (avg i a b f) := by
  have hj : Continuous (fun p : SpatialPoint × ℝ => f (update p.1 i p.2)) := hf.comp (continuous_update i)
  have hc := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (z : SpatialPoint) (t : ℝ) => f (update z i t)) hj (isCompact_Icc (a := a i) (b := b i))
  have hi : Continuous (fun z => ∫ t in Ico (a i) (b i), f (update z i t)) := by
    have he : (fun z => ∫ t in Ico (a i) (b i), f (update z i t)) =
        (fun z => ∫ t in Icc (a i) (b i), f (update z i t)) := by
      funext z; exact setIntegral_congr_set Ico_ae_eq_Icc
    rw [he]; exact hc
  exact continuous_const.mul hi

theorem split_preserving (i : Fin 3) (a b : SpatialPoint) :
    MeasurePreserving (split i : SpatialPoint → ℝ × (Fin 2 → ℝ))
      (Measure.pi (edgeMeasure a b)) ((edgeMeasure a b i).prod (rest i a b)) :=
  measurePreserving_piFinSuccAbove (edgeMeasure a b) i

theorem integrable_split (i : Fin 3) (a b : SpatialPoint) {g : SpatialPoint → ℝ}
    (hg : Integrable g (Measure.pi (edgeMeasure a b))) :
    Integrable (fun p : ℝ × (Fin 2 → ℝ) => g (ins i p.1 p.2))
      ((edgeMeasure a b i).prod (rest i a b)) := by
  have he : ((fun p => g ((split i).symm p)) ∘ (split i : SpatialPoint → ℝ × (Fin 2 → ℝ))) = g := by
    funext z; exact congrArg g ((split i).symm_apply_apply z)
  change Integrable (fun p => g ((split i).symm p)) _
  exact ((split_preserving i a b).integrable_comp_emb (split i).measurableEmbedding).mp (by rw [he]; exact hg)

theorem integrable_iterated (i : Fin 3) (a b : SpatialPoint) {g : SpatialPoint → ℝ}
    (hg : Integrable g (Measure.pi (edgeMeasure a b))) :
    Integrable (fun y => ∫ t, g (ins i t y) ∂edgeMeasure a b i) (rest i a b) :=
  (integrable_split i a b hg).integral_prod_right

theorem integral_box (i : Fin 3) (a b : SpatialPoint) {g : SpatialPoint → ℝ}
    (hg : Integrable g (Measure.pi (edgeMeasure a b))) :
    (∫ z in box a b, g z) = ∫ y, (∫ t, g (ins i t y) ∂edgeMeasure a b i) ∂rest i a b := by
  have he : (fun z => g ((split i).symm (split i z))) = g := by
    funext z; exact congrArg g ((split i).symm_apply_apply z)
  have hc := (split_preserving i a b).integral_comp' (fun p => g ((split i).symm p))
  rw [he] at hc
  rw [volume_restrict_box, hc]
  exact integral_prod_symm _ (integrable_split i a b hg)

theorem avg_update (i : Fin 3) (a b : SpatialPoint) (f : SpatialPoint → ℝ) (z : SpatialPoint) (t : ℝ) :
    avg i a b f (update z i t) = avg i a b f z := by
  unfold avg; simp only [update_idem]

theorem avg_ins (i : Fin 3) (a b : SpatialPoint) (f : SpatialPoint → ℝ) (y : Fin 2 → ℝ) (t : ℝ) :
    avg i a b f (ins i t y) = (b i-a i)⁻¹ * ∫ s in Ico (a i) (b i), f (ins i s y) := by
  unfold avg; simp only [update_ins]

theorem contraction (i : Fin 3) (a b : SpatialPoint) (hab : ∀ j, a j < b j)
    {f : SpatialPoint → ℝ} (hf : Continuous f) :
    (∫ z in box a b, (avg i a b f z)^2) ≤ ∫ z in box a b, (f z)^2 := by
  have hl := box_integrable_of_continuous ((continuous_avg i a b hf).pow 2) a b
  have hr := box_integrable_of_continuous (hf.pow 2) a b
  rw [integral_box i a b hl, integral_box i a b hr]
  apply integral_mono (integrable_iterated i a b hl) (integrable_iterated i a b hr)
  intro y
  have h := normalized_edge_square (fun t => f (ins i t y)) (hf.comp (continuous_ins i y)) (hab i)
  simpa only [edgeMeasure, avg_ins] using h

theorem section_estimate (i : Fin 3) (a b : SpatialPoint) (hab : ∀ j, a j < b j)
    {f : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (y : Fin 2 → ℝ) :
    (∫ t, (f (ins i t y)-avg i a b f (ins i t y))^2 ∂edgeMeasure a b i) ≤
    (b i-a i)^2 * ∫ t, (spatialCoordDeriv f (ins i t y) i)^2 ∂edgeMeasure a b i := by
  let g : ℝ → ℝ := fun t => f (update (ins i 0 y) i t)
  have hg : ContDiff ℝ (∞ : WithTop ℕ∞) g := hf.comp (contDiff_update _ (ins i 0 y) i)
  have hd : ∀ t, deriv g t = spatialCoordDeriv f (ins i t y) i := by
    intro t
    unfold g spatialCoordDeriv
    have he : (fun s => f (update (ins i t y) i s)) = (fun s => f (update (ins i 0 y) i s)) := by
      simp only [update_ins]
    rw [he]
    simp only [ins, Fin.insertNth_apply_same]
  have h := KWCIntervalPoincare.interval_cell_average g hg (hab i)
  simp only [hd] at h
  simpa only [g, update_ins, edgeMeasure, avg_ins] using h

theorem coordinate_estimate (i : Fin 3) (a b : SpatialPoint) (hab : ∀ j, a j < b j)
    {f : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    (∫ z in box a b, (f z-avg i a b f z)^2) ≤
      (b i-a i)^2 * ∫ z in box a b, (spatialCoordDeriv f z i)^2 := by
  have hl := box_integrable_of_continuous ((hf.continuous.sub (continuous_avg i a b hf.continuous)).pow 2) a b
  have hr : Integrable (fun z => (spatialCoordDeriv f z i)^2) (Measure.pi (edgeMeasure a b)) :=
    box_integrable_of_continuous ((KWCSliceWeakDerivative.D3_continuous f hf i).pow 2) a b
  rw [integral_box i a b hl, integral_box i a b hr, ← integral_const_mul]
  exact integral_mono (integrable_iterated i a b hl) ((integrable_iterated i a b hr).const_mul _)
    (fun y => section_estimate i a b hab hf y)

end KWCCoordinateBox

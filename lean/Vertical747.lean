import AnalyticShapes713
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit false
noncomputable section
namespace KerRealInfinityRows747
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure MeasureTheory Filter Set
open MeasureTheory.Measure
open scoped ENNReal Topology

noncomputable def heightEquiv : SpatialPoint ≃ᵐ (ℝ × (Fin 2 → ℝ)) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2

theorem heightEquiv_symm (p : ℝ × (Fin 2 → ℝ)) :
    heightEquiv.symm p = ![p.2 0, p.2 1, p.1] := by
  ext i
  fin_cases i <;> simp [heightEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Fin.insertNth_apply_below, Fin.insertNth_apply_above]
  rfl

theorem height_preserving :
    MeasurePreserving heightEquiv.symm
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) spatialMeasure := by
  have h : MeasurePreserving heightEquiv.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have hr := h.restrict_preimage_emb heightEquiv.symm.measurableEmbedding spatialH
  have he : heightEquiv.symm ⁻¹' spatialH = (Ioi (0 : ℝ)) ×ˢ univ := by
    ext p
    simp [heightEquiv_symm, spatialH]
  rw [he] at hr
  change MeasurePreserving heightEquiv.symm
    (((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))).restrict
      ((Ioi (0 : ℝ)) ×ˢ univ)) (volume.restrict spatialH) at hr
  simpa only [spatialMeasure, ← Measure.prod_restrict, Measure.restrict_univ] using hr

theorem strandRadius_height (a : ℝ) (z : SpatialPoint) : |z 2| ≤ strandRadius a z := by
  unfold strandRadius
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (z 0-a), sq_nonneg (z 1)]

theorem weight_lower {a M : ℝ} {weight : SpatialPoint → ℝ}
    (hw : WeightBound a M weight) {z : SpatialPoint} (hz : 0 < z 2) :
    Real.exp (-M) * (z 2)^3 ≤ weight z := by
  have h1 := strandRadius_height a z
  have h2 := strandRadius_height (-a) z
  rw [abs_of_pos hz] at h1 h2
  have he := Real.exp_pos (-M)
  have hl := (hw.2.2 z hz).1
  have hmul : (z 2)^2 ≤ strandRadius a z * strandRadius (-a) z := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  nlinarith [mul_le_mul_of_nonneg_left hmul (mul_nonneg he.le hz.le)]

/-- A nonzero height-independent coefficient gives a nonintegrable vertical tail.
Only y > 1 is needed; no bottom trace or measurability of c is used. -/
theorem vertical_fibre_zero (a M : ℝ) (weight : SpatialPoint → ℝ)
    (hw : WeightBound a M weight) (g : SpatialPoint → PairValue)
    (q : Fin 2 → ℝ) (c : PairValue)
    (hint : Integrable (fun y : ℝ => ‖heightDivide 1 g ![q 0,q 1,y]‖^2)
      (volume.restrict (Ioi 0)))
    (hrep : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      g ![q 0,q 1,y] = weight ![q 0,q 1,y] • c) : c = 0 := by
  have hsub : Ioi (1 : ℝ) ⊆ Ioi (0 : ℝ) := by
    intro y hy
    change (1 : ℝ) < y at hy
    change (0 : ℝ) < y
    linarith
  have hint1 := hint.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hrep1 : ∀ᵐ y ∂(volume.restrict (Ioi (1 : ℝ))),
      g ![q 0,q 1,y] = weight ![q 0,q 1,y] • c :=
    hrep.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hconst : Integrable (fun _ : ℝ => (Real.exp (-M) * ‖c‖)^2)
      (volume.restrict (Ioi 1)) := by
    apply hint1.mono' aestronglyMeasurable_const
    filter_upwards [hrep1, ae_restrict_mem measurableSet_Ioi] with y hrep hy
    have hy0 : 0 < y := lt_trans zero_lt_one hy
    have hl := weight_lower hw (z := ![q 0,q 1,y]) hy0
    change Real.exp (-M) * y^3 ≤ weight ![q 0,q 1,y] at hl
    have he := Real.exp_pos (-M)
    have hwpos : 0 < weight ![q 0,q 1,y] := by
      have : 0 < Real.exp (-M) * y^3 := mul_pos he (pow_pos hy0 _)
      exact lt_of_lt_of_le this hl
    have hl' : Real.exp (-M) * y ≤ weight ![q 0,q 1,y] := by
      have : y ≤ y^3 := by
        have hy1 : 1 < y := hy
        nlinarith [mul_nonneg (sub_nonneg.mpr hy1.le) (sq_nonneg y)]
      exact (mul_le_mul_of_nonneg_left this he.le).trans hl
    have hn : Real.exp (-M) * ‖c‖ ≤ ‖heightDivide 1 g ![q 0,q 1,y]‖ := by
      have hcoord : (![q 0,q 1,y] : SpatialPoint) 2 = y := by simp
      simp only [heightDivide, pow_one, hcoord, hrep, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hy0, abs_of_pos hwpos]
      have := (le_div_iff₀ hy0).2 hl'
      simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right this (norm_nonneg c)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (heightDivide 1 g ![q 0,q 1,y]),
      mul_nonneg he.le (norm_nonneg c)]
  have hc0 : (Real.exp (-M) * ‖c‖)^2 = 0 := by
    have hc := integrableOn_const.mp hconst
    simpa only [Real.volume_Ioi, lt_self_iff_false, or_false] using hc
  have : ‖c‖ = 0 := by
    rcases mul_eq_zero.mp (pow_eq_zero hc0) with h | h
    · exact False.elim (Real.exp_ne_zero _ h)
    · exact h
  exact norm_eq_zero.mp this

theorem verticalExclusion : KWSequential713.VerticalExclusion := by
  intro a M weight hw g c hg hrep
  have hi : Integrable (fun z => ‖heightDivide 1 g z‖^2) spatialMeasure :=
    hg.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hip := (height_preserving.integrable_comp hi.aestronglyMeasurable).2 hi
  have hrp := height_preserving.quasiMeasurePreserving.ae hrep
  have hrq := ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hrp)
  have hc : ∀ᵐ q : (Fin 2 → ℝ) ∂volume, c q = 0 := by
    filter_upwards [hip.prod_left_ae, hrq] with q hiq hrq
    apply vertical_fibre_zero a M weight hw g q (c q)
    · simpa only [Function.comp_apply, heightEquiv_symm] using hiq
    · have hq : (![q 0,q 1] : Fin 2 → ℝ) = q := by
        ext i
        fin_cases i <;> rfl
      simpa [heightEquiv_symm, hq] using hrq
  rw [Filter.EventuallyEq, ← height_preserving.map_eq,
    heightEquiv.symm.measurableEmbedding.ae_map_iff]
  filter_upwards [hrp, quasiMeasurePreserving_snd.ae hc] with p hp hc
  rw [hp]
  have hq : (![heightEquiv.symm p 0, heightEquiv.symm p 1] : Fin 2 → ℝ) = p.2 := by
    rw [heightEquiv_symm]
    ext i
    fin_cases i <;> simp
  rw [hq, hc, smul_zero]
  rfl

end KerRealInfinityRows747

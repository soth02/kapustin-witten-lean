import Pt379

/-!
# Job energy-stepc3-seamsmall-lean-379: card (c), `PtDiff -> SeamSmall` (the L2 integral step)

The L2 step uses `MemLp.of_le` against `g = Calg0 * om * sqrt(yDensity v)`, whose square is integrable by the
accepted `spatialDensity_integrable` (opus-lean-008) and `yDensity_le` (298).  The only named integrability Prop is
`KnotOutMeas p`: the knot model output `knotHOutN p v` is a.e.-strongly measurable for `SliceCore` inputs
(it gives the measurability of `seamDiff = Hpt - knotHOutN` through `seam0_fun`).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3SeamSmall379

open MeasureTheory KWA3StaticSlices KWStaticKWAlgebra
open KWEnergyStepC3S10Lean298 KWEnergyStepC3S10N349 KWEnergyStepC3AK083N361

/-- **Named integrability Prop** (the one (i-) residual): the knot model output is a.e.-strongly measurable. -/
def KnotOutMeas (p : ℝ) : Prop :=
  ∀ v : SliceCorrection, KWA3SliceCore.SliceCore v →
    AEStronglyMeasurable (knotHOutN p v) KWA3SliceMeasure.spatialMeasure

theorem yDensity_aesm (v : SliceCorrection) (hv : KWA3SliceCore.SliceCore v) :
    AEStronglyMeasurable (yDensity v) KWA3SliceMeasure.spatialMeasure := by
  have hc : Continuous (KWA3SliceCore.sliceValue v) := hv.1.continuous
  have h1 : ∀ i k, Measurable (fun z => v.1 z i k) := fun i k =>
    ((continuous_apply k).comp ((continuous_apply i).comp (continuous_fst.comp hc))).measurable
  have h2 : ∀ i k, Measurable (fun z => v.2 z i k) := fun i k =>
    ((continuous_apply k).comp ((continuous_apply i).comp (continuous_snd.comp hc))).measurable
  have hy : Measurable (fun z : SpatialPoint => z 2) := (continuous_apply 2).measurable
  have hm : Measurable (yDensity v) := by
    unfold yDensity
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (((h1 i k).div hy).pow_const 2).add (((h2 i k).div hy).pow_const 2)
  exact hm.aestronglyMeasurable

theorem yDensity_integrable (v : SliceCorrection) (hv : KWA3SliceCore.SliceCore v) :
    Integrable (yDensity v) KWA3SliceMeasure.spatialMeasure :=
  (KWPhysConeEnergy.spatialDensity_integrable hv).mono' (yDensity_aesm v hv)
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (yDensity_nonneg v z)]; exact yDensity_le v z)

/-- **Card (c)**: `PtDiff -> SeamSmall` with the explicit constants `Calg0`, `om`. -/
theorem seamSmall_of_ptDiff (d : KWTargetApproximation.Data) (j : Fin 2) (dp om K0 : ℝ)
    (hom : 0 ≤ om) (hK : K0 * Calg0 * om < 1 / 2)
    (hM : KnotOutMeas (KWTargetApproximation.center d j)) (h : PtDiff d j dp om) :
    SeamSmall d j dp K0 := by
  refine ⟨Calg0, om, Calg0_nonneg, hom, hK, fun v hv hm hs => ?_⟩
  have hc0 : 0 ≤ Calg0 * om := mul_nonneg Calg0_nonneg hom
  have hpt : ∀ z, ‖seamDiff d (KWTargetApproximation.center d j) v z‖
      ≤ Calg0 * om * Real.sqrt (yDensity v z) := by
    intro z
    by_cases hz : z ∈ tsupport (KWA3SliceCore.sliceValue v)
    · exact seamDiff_pt d j dp om h v z (hs hz) (hv.2.2 hz)
    · have h0 : KWA3SliceCore.sliceValue v z = 0 := image_eq_zero_of_nmem_tsupport hz
      have hle := norm_seamDiff_le d (KWTargetApproximation.center d j) v z
      rw [h0, norm_zero, mul_zero] at hle
      exact le_trans hle (mul_nonneg hc0 (Real.sqrt_nonneg _))
  have hmeas : AEStronglyMeasurable (seamDiff d (KWTargetApproximation.center d j) v)
      KWA3SliceMeasure.spatialMeasure := by
    rw [← seam0_fun d _ v]; exact hm.1.sub (hM v hv)
  have hYm := yDensity_aesm v hv
  have hYi := yDensity_integrable v hv
  set g : SpatialPoint → ℝ := fun z => Calg0 * om * Real.sqrt (yDensity v z) with hgdef
  have hgm : AEStronglyMeasurable g KWA3SliceMeasure.spatialMeasure :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hYm).const_mul (Calg0 * om)
  have hsq : (fun z => g z ^ 2) = fun z => (Calg0 * om) ^ 2 * yDensity v z := by
    funext z; simp only [hgdef]; rw [mul_pow, Real.sq_sqrt (yDensity_nonneg v z)]
  have hg2 : MemLp g 2 KWA3SliceMeasure.spatialMeasure := by
    refine (memLp_two_iff_integrable_sq hgm).2 ?_
    rw [hsq]; exact hYi.const_mul _
  have hle : ∀ᵐ z ∂KWA3SliceMeasure.spatialMeasure,
      ‖seamDiff d (KWTargetApproximation.center d j) v z‖ ≤ ‖g z‖ :=
    ae_of_all _ fun z => (hpt z).trans (Real.le_norm_self _)
  have hδ : MemLp (seamDiff d (KWTargetApproximation.center d j) v) 2 KWA3SliceMeasure.spatialMeasure :=
    hg2.of_le hmeas hle
  refine ⟨hδ, ?_⟩
  have h1 : ‖hδ.toLp (seamDiff d (KWTargetApproximation.center d j) v)‖ ≤ ‖hg2.toLp g‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]; exact ENNReal.toReal_mono hg2.2.ne (eLpNorm_mono_ae hle)
  have hI : ∫ a, ‖g a‖ ^ (ENNReal.toReal 2) ∂KWA3SliceMeasure.spatialMeasure
      = (Calg0 * om) ^ 2 * ∫ a, yDensity v a ∂KWA3SliceMeasure.spatialMeasure := by
    rw [← integral_mul_left]
    congr 1; funext a
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact congrFun hsq a
  have hIn : 0 ≤ ∫ a, yDensity v a ∂KWA3SliceMeasure.spatialMeasure := integral_nonneg (yDensity_nonneg v)
  have h2 : ‖hg2.toLp g‖ = Calg0 * om * yNorm v := by
    rw [Lp.norm_toLp, hg2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, hI,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_nonneg (sq_nonneg _) hIn) _), ENNReal.toReal_ofNat,
      ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc0, yNorm]
  exact h1.trans h2.le

/-- Consumer form: a pointwise-small family of knot radii gives the 361 row `KnotSmall083 d`. -/
theorem knotSmall083_of_ptDiff (d : KWTargetApproximation.Data)
    (hM : ∀ j : Fin 2, KnotOutMeas (KWTargetApproximation.center d j))
    (hP : ∀ K0 : ℝ, 0 < K0 → ∀ j : Fin 2, ∃ dp om : ℝ, 0 < dp ∧ dp < d.a / 2 ∧ 0 ≤ om ∧
      K0 * Calg0 * om < 1 / 2 ∧ PtDiff d j dp om) :
    KnotSmall083 d := by
  intro _ _ _ K0 hK0 j
  obtain ⟨dp, om, h1, h2, h3, h4, h5⟩ := hP K0 hK0 j
  exact ⟨dp, h1, h2, seamSmall_of_ptDiff d j dp om K0 h3 h4 (hM j) h5⟩

end KWEnergyStepC3SeamSmall379

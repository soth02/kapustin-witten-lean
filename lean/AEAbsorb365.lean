import AEPointwise332
import Link315

/-!
# AEAbsorb from AE_pointwise (332) times a boundary-normalised far-set decay Prop

(a) Summarized here; the verbatim Lean text with path:line is in STATEMENT.md:
* `AEAbsorb d R0 C2` (Link315.lean:25): for `R0 ≤ R`, `v` in `SliceCore` with `MemLp (Hpt d v)` and
  `tsupport (sliceValue v) ⊆ farSet R`, `∃ hm2 : MemLp (H2 v)`, `C2 * ‖Hpt d v - H2 v‖_2 ≤ ‖coreElement v hv‖ / 2`.
* `AE_pointwise d v z` (AEPointwise332.lean:13):
  `‖(Hpt d v − H2 v) z‖ ≤ 2 * (fnorm (dA d z) + fnorm (dP d z)) * wnorm (v.1 z, v.2 z)`.

The right side of `AEAbsorb` is the E3 norm, whose jet contains the Hardy coefficient `v / z 2`
(`sliceEnergyJet`, index `i.1 = 0`).  Hence the decay row is stated in the boundary-normalised variable
`y = z 2` (084 E-P6: `ω_E(R) = sup_{r>R, y>0} y(|δA| + |δΦ|)`), and absorption needs `4 C2 η ≤ 1`
(084 E-A1: `C2 · C_alg · ω_E(R0) ≤ 1/2` with `C_alg = 2`).

(b) `aeAbsorb_of_farDecay`: `FarDecay d R0 η`, `0 ≤ η`, `0 ≤ C2`, `4 * C2 * η ≤ 1` and the named
measurability Prop `H2Meas` give `AEAbsorb d R0 C2`.
(c) `endHyp_H2_of_farDecay`, `S8Concl_of_MW43_farDecay`: the 315 seam with `AEAbsorb` replaced by `FarDecay`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.AEAbsorb365

open MeasureTheory KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy KWCSliceJets
open KWEnergyStepC3H2Model315

/-- Pointwise size of the background difference (Euclidean `fnorm`, H2Model315:172). -/
def bgDiff (d : KWTargetApproximation.Data) (z : SpatialPoint) : ℝ :=
  fnorm (dA d z) + fnorm (dP d z)

/-- **Named written row** (084 E-P6 / E-A1, 016E eq. (1); NOT proved here): on the far set `r > R0`,
in the boundary-normalised variable, `z 2 * (|δA| + |δΦ|) ≤ η`. -/
def FarDecay (d : KWTargetApproximation.Data) (R0 η : ℝ) : Prop :=
  ∀ z : SpatialPoint, z ∈ KWEnergyStepC3S8Lean297.farSet R0 → 0 < z 2 → z 2 * bgDiff d z ≤ η

/-- **Named measurability Prop** (the one extra hypothesis of outcome (i-)): the model operator
`H2 = slotOp bg2` maps a `SliceCore` field to an a.e.-strongly-measurable output. -/
def H2Meas : Prop :=
  ∀ v : SliceCorrection, SliceCore v → AEStronglyMeasurable (H2 v) spatialMeasure

/-- A radial `K / r` background bound (the written O(1/r) rate of 084 E-P6) gives `FarDecay` with `η = K`,
because `z 2 ≤ rad z`. -/
theorem farDecay_of_radial (d : KWTargetApproximation.Data) (R0 K : ℝ)
    (h : ∀ z : SpatialPoint, z ∈ KWEnergyStepC3S8Lean297.farSet R0 → bgDiff d z * KWEnergyStepC3S7Lean246.rad z ≤ K) :
    FarDecay d R0 K := by
  intro z hz hz2
  have hr : z 2 ≤ KWEnergyStepC3S7Lean246.rad z := by
    unfold KWEnergyStepC3S7Lean246.rad
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hb : 0 ≤ bgDiff d z := by
    unfold bgDiff fnorm; positivity
  have := h z hz
  nlinarith [mul_le_mul_of_nonneg_left hr hb]

theorem wnorm_sq (w : KWStaticKWAlgebra.Fields × KWStaticKWAlgebra.Fields) :
    wnorm w ^ 2 = ∑ i, ∑ k, w.1 i k ^ 2 + ∑ i, ∑ k, w.2 i k ^ 2 := by
  unfold wnorm
  rw [Real.sq_sqrt (by positivity)]

/-- Hardy lower bound of the jet: `(|v(z)| / z 2)^2 ≤ ‖sliceEnergyJet v z‖^2`. -/
theorem hardy_le_jet_sq (v : SliceCorrection) (z : SpatialPoint) :
    (wnorm (v.1 z, v.2 z) / z 2) ^ 2 ≤ ‖sliceEnergyJet v z‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fintype.sum_prod_type]
  have h0 : (wnorm (v.1 z, v.2 z) / z 2) ^ 2 =
      ∑ s : KWRegularityImports.Slot, ‖sliceEnergyJet v z ((0 : Fin 4), s)‖ ^ 2 := by
    rw [div_pow, wnorm_sq]
    simp only [sliceEnergyJet, sliceCoefficient, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type,
      Fin.sum_univ_two, WithLp.equiv_symm_pi_apply, Fin.val_zero, dite_true, div_pow, Finset.sum_div]
    simp [add_div, Finset.sum_div]
  rw [h0]
  exact Finset.single_le_sum (f := fun a : Fin 4 => ∑ s : KWRegularityImports.Slot, ‖sliceEnergyJet v z (a, s)‖ ^ 2)
    (fun a _ => Finset.sum_nonneg (fun s _ => by positivity)) (Finset.mem_univ 0)

theorem hardy_le_jet (v : SliceCorrection) (z : SpatialPoint) (hz : 0 < z 2) :
    wnorm (v.1 z, v.2 z) / z 2 ≤ ‖sliceEnergyJet v z‖ := by
  have h := Real.sqrt_le_sqrt (hardy_le_jet_sq v z)
  have hw : 0 ≤ wnorm (v.1 z, v.2 z) / z 2 := div_nonneg (Real.sqrt_nonneg _) hz.le
  rwa [Real.sqrt_sq hw, Real.sqrt_sq (norm_nonneg _)] at h

/-- **First test / pointwise composition**: at a far-set point of the half-space, AE_pointwise times
`FarDecay` bounds the multiplier by `2 η` times the Hardy coefficient. -/
theorem pointwise_far (d : KWTargetApproximation.Data) (R0 η : ℝ) (hD : FarDecay d R0 η)
    (v : SliceCorrection) (z : SpatialPoint) (hz : z ∈ KWEnergyStepC3S8Lean297.farSet R0) (hz2 : 0 < z 2) :
    ‖(KWE3HExt146.Hpt d v - H2 v) z‖ ≤ 2 * η * (wnorm (v.1 z, v.2 z) / z 2) := by
  have h1 := Calg332.AE_pointwise d v z
  have h2 := hD z hz hz2
  have hw : 0 ≤ wnorm (v.1 z, v.2 z) := Real.sqrt_nonneg _
  have hb : bgDiff d z ≤ η / z 2 := by rw [le_div_iff₀ hz2]; linarith
  calc ‖(KWE3HExt146.Hpt d v - H2 v) z‖ ≤ 2 * bgDiff d z * wnorm (v.1 z, v.2 z) := h1
    _ ≤ 2 * (η / z 2) * wnorm (v.1 z, v.2 z) := by gcongr
    _ = 2 * η * (wnorm (v.1 z, v.2 z) / z 2) := by ring

/-- Off the support of `v` the multiplier vanishes (AE_pointwise with `wnorm 0 = 0`). -/
theorem pointwise_off (d : KWTargetApproximation.Data) (v : SliceCorrection) (z : SpatialPoint)
    (hz : z ∉ tsupport (sliceValue v)) : ‖(KWE3HExt146.Hpt d v - H2 v) z‖ ≤ 0 := by
  have h0 : sliceValue v z = 0 := image_eq_zero_of_nmem_tsupport hz
  have h01 : v.1 z = 0 := congrArg Prod.fst h0
  have h02 : v.2 z = 0 := congrArg Prod.snd h0
  have h1 := Calg332.AE_pointwise d v z
  rw [h01, h02] at h1
  have hw : wnorm ((0 : KWStaticKWAlgebra.Fields), (0 : KWStaticKWAlgebra.Fields)) = 0 := by
    simp [wnorm]
  rw [hw, mul_zero] at h1
  exact h1

theorem measurableSet_spatialH : MeasurableSet spatialH :=
  measurableSet_lt measurable_const (measurable_pi_apply 2)

/-- The a.e. pointwise absorption bound against the jet, on the support hypothesis of `AEAbsorb`. -/
theorem ae_bound (d : KWTargetApproximation.Data) (R0 η : ℝ) (hD : FarDecay d R0 η) (hη : 0 ≤ η)
    (R : ℝ) (hR : R0 ≤ R) (v : SliceCorrection)
    (hs : tsupport (sliceValue v) ⊆ KWEnergyStepC3S8Lean297.farSet R) :
    ∀ᵐ z ∂spatialMeasure, ‖(KWE3HExt146.Hpt d v - H2 v) z‖ ≤ (2 * η) * ‖sliceEnergyJet v z‖ := by
  have hH : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH := by
    unfold spatialMeasure; exact ae_restrict_mem measurableSet_spatialH
  filter_upwards [hH] with z hz
  have hz2 : 0 < z 2 := hz
  by_cases hsupp : z ∈ tsupport (sliceValue v)
  · have hzR : z ∈ KWEnergyStepC3S8Lean297.farSet R0 := by
      have := hs hsupp
      show R0 < KWEnergyStepC3S7Lean246.rad z
      exact lt_of_le_of_lt hR this
    calc ‖(KWE3HExt146.Hpt d v - H2 v) z‖ ≤ 2 * η * (wnorm (v.1 z, v.2 z) / z 2) :=
          pointwise_far d R0 η hD v z hzR hz2
      _ ≤ 2 * η * ‖sliceEnergyJet v z‖ := by
          gcongr
          exact hardy_le_jet v z hz2
  · have := pointwise_off d v z hsupp
    have : 0 ≤ (2 * η) * ‖sliceEnergyJet v z‖ := by positivity
    linarith

/-- **(b) Reduction.** `AEAbsorb d R0 C2` from the written decay row `FarDecay d R0 η` with the explicit
constant condition `4 * C2 * η ≤ 1` (= 084 E-A1 `C2 · C_alg · ω_E(R0) ≤ 1/2`, `C_alg = 2` from 332),
plus the named measurability Prop `H2Meas`. -/
theorem aeAbsorb_of_farDecay (d : KWTargetApproximation.Data) (R0 C2 η : ℝ)
    (hD : FarDecay d R0 η) (hη : 0 ≤ η) (hC2 : 0 ≤ C2) (hconst : 4 * C2 * η ≤ 1) (hH2 : H2Meas) :
    AEAbsorb d R0 C2 := by
  intro R hR v hv hm hs
  set G : SliceJetL2 := (KWE3JetCarrier121.coreElement v hv : SliceJetL2) with hGdef
  have hGae : (fun z => (G : Lp SliceJetValue 2 spatialMeasure) z) =ᵐ[spatialMeasure] sliceEnergyJet v :=
    KWE3JetCarrier121.coreElement_represents v hv
  have hB := ae_bound d R0 η hD hη R hR v hs
  have hBG : ∀ᵐ z ∂spatialMeasure,
      ‖(KWE3HExt146.Hpt d v - H2 v) z‖ ≤ (2 * η) * ‖(G : Lp SliceJetValue 2 spatialMeasure) z‖ := by
    filter_upwards [hB, hGae] with z h1 h2
    rw [h2]; exact h1
  have hDm : MemLp (KWE3HExt146.Hpt d v - H2 v) 2 spatialMeasure :=
    MemLp.of_le_mul (Lp.memLp (G : Lp SliceJetValue 2 spatialMeasure)) (hm.1.sub (hH2 v hv)) hBG
  have hm2 : MemLp (H2 v) 2 spatialMeasure := by
    have h := hm.sub hDm
    rwa [sub_sub_cancel] at h
  refine ⟨hm2, ?_⟩
  have hF : ∀ᵐ z ∂spatialMeasure,
      ‖(hm.toLp (KWE3HExt146.Hpt d v) - hm2.toLp (H2 v) : Lp _ 2 spatialMeasure) z‖ ≤
        (2 * η) * ‖(G : Lp SliceJetValue 2 spatialMeasure) z‖ := by
    filter_upwards [Lp.coeFn_sub (hm.toLp (KWE3HExt146.Hpt d v)) (hm2.toLp (H2 v)),
      hm.coeFn_toLp, hm2.coeFn_toLp, hBG] with z h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3]
    simpa using h4
  have hN := Lp.norm_le_mul_norm_of_ae_le_mul hF
  have hGn : ‖KWE3JetCarrier121.coreElement v hv‖ = ‖(G : Lp SliceJetValue 2 spatialMeasure)‖ := rfl
  rw [hGn]
  have hG0 : 0 ≤ ‖(G : Lp SliceJetValue 2 spatialMeasure)‖ := norm_nonneg _
  calc C2 * ‖hm.toLp (KWE3HExt146.Hpt d v) - hm2.toLp (H2 v)‖
      ≤ C2 * ((2 * η) * ‖(G : Lp SliceJetValue 2 spatialMeasure)‖) := mul_le_mul_of_nonneg_left hN hC2
    _ = (4 * C2 * η) * (‖(G : Lp SliceJetValue 2 spatialMeasure)‖ / 2) := by ring
    _ ≤ 1 * (‖(G : Lp SliceJetValue 2 spatialMeasure)‖ / 2) := by gcongr
    _ = ‖(G : Lp SliceJetValue 2 spatialMeasure)‖ / 2 := one_mul _

/-- **(c)** The 315 `EndHyp` at `H2` with `AEAbsorb` replaced by the written decay row `FarDecay`. -/
theorem endHyp_H2_of_farDecay (d : KWTargetApproximation.Data) (R0 C2 η : ℝ) (hMW : MW43 C2)
    (hD : FarDecay d R0 η) (hη : 0 ≤ η) (hconst : 4 * C2 * η ≤ 1) (hH2 : H2Meas) :
    KWEnergyStepC3S8Lean297.EndHyp d H2 R0 C2 :=
  endHyp_H2 d R0 C2 hMW (aeAbsorb_of_farDecay d R0 C2 η hD hη hMW.1 hconst hH2)

/-- **(c)** S8 at `R0` with `C_E = 2 C2` from MW 4.3, the written decay row and `H2Meas`. -/
theorem S8Concl_of_MW43_farDecay (d : KWTargetApproximation.Data) (R0 C2 η : ℝ) (hMW : MW43 C2)
    (hD : FarDecay d R0 η) (hη : 0 ≤ η) (hconst : 4 * C2 * η ≤ 1) (hH2 : H2Meas) :
    KWEnergyStepC3S8Lean297.S8Concl d R0 (2 * C2) :=
  S8Concl_of_MW43 d R0 C2 hMW (aeAbsorb_of_farDecay d R0 C2 η hD hη hMW.1 hconst hH2)

end KWEnergyStepC3H2Model315.AEAbsorb365

import Bg2Meas399

/-!
# FarDecay408 (job energy-stepc3-fardecay-lean-408): `FarDecay` from the written E-P6 rate

084 PROOF.md E-P6 (:129-135) states, in the boundary-normalised variable `y = z 2`,
`y (|δA| + |δΦ|) ≤ 53 A R_*/r + 39 a²/r²`, i.e. `ω_E(R) ≤ (53 A R_* + 10 a)/R`: an `O(1/r)` rate for
`y · bgDiff`.  `EP6Rate d R0 K` is that row as one named Prop on the typed objects
(`farSet`, `rad`, `bgDiff`), with the positive radius of validity folded in.  The constants `A`, `R_*`, `a`
are not typed objects of `KWTargetApproximation.Data` (its `scalar` field is arbitrary), so the rate is not
provable for every `d` at the pin; this module is outcome (i-).

(b) `farDecay_of_EP6 : EP6Rate d R0 K → FarDecay d R0 (K / R0)`.
(c) `S8Concl_of_MW43_EP6`: binders `MW43 C2`, `EP6Rate d R0 K`, `4 * C2 * (K / R0) ≤ 1`.
Also `S8Concl_of_MW43_farDecay'`: the 399 export with `hη` discharged (binders `MW43`, `FarDecay`, `hconst`).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.FarDecay408

open KWA3StaticSlices KWEnergyStepC3H2Model315

/-- **Named written row** (084 E-P6 :129-135, NOT proved here): on the far set `r > R0 > 0`,
`y (|δA| + |δΦ|) ≤ K / r`, written multiplied out. -/
def EP6Rate (d : KWTargetApproximation.Data) (R0 K : ℝ) : Prop :=
  0 < R0 ∧ ∀ z : SpatialPoint, z ∈ KWEnergyStepC3S8Lean297.farSet R0 → 0 < z 2 →
    z 2 * AEAbsorb365.bgDiff d z * KWEnergyStepC3S7Lean246.rad z ≤ K

theorem z2_le_rad (z : SpatialPoint) : z 2 ≤ KWEnergyStepC3S7Lean246.rad z := by
  unfold KWEnergyStepC3S7Lean246.rad
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]

theorem bgDiff_nonneg (d : KWTargetApproximation.Data) (z : SpatialPoint) : 0 ≤ AEAbsorb365.bgDiff d z := by
  unfold AEAbsorb365.bgDiff fnorm; positivity

/-- A far point on the positive `z 2` axis: `(0, 0, max R0 0 + 1)`. -/
def wit (R0 : ℝ) : SpatialPoint := ![0, 0, max R0 0 + 1]

theorem wit_two (R0 : ℝ) : wit R0 2 = max R0 0 + 1 := rfl

theorem wit_pos (R0 : ℝ) : 0 < wit R0 2 := by
  rw [wit_two]; have := le_max_right R0 0; linarith

theorem wit_far (R0 : ℝ) : wit R0 ∈ KWEnergyStepC3S8Lean297.farSet R0 := by
  show R0 < KWEnergyStepC3S7Lean246.rad (wit R0)
  have h := z2_le_rad (wit R0)
  rw [wit_two] at h
  have := le_max_left R0 0
  linarith

/-- `FarDecay` is never vacuous: it forces `0 ≤ η` (the far set meets `0 < z 2`). -/
theorem eta_nonneg_of_farDecay (d : KWTargetApproximation.Data) (R0 η : ℝ)
    (hD : AEAbsorb365.FarDecay d R0 η) : 0 ≤ η :=
  le_trans (mul_nonneg (wit_pos R0).le (bgDiff_nonneg d _)) (hD (wit R0) (wit_far R0) (wit_pos R0))

theorem K_nonneg (d : KWTargetApproximation.Data) (R0 K : ℝ) (hE : EP6Rate d R0 K) : 0 ≤ K :=
  le_trans (mul_nonneg (mul_nonneg (wit_pos R0).le (bgDiff_nonneg d _)) (Real.sqrt_nonneg _))
    (hE.2 (wit R0) (wit_far R0) (wit_pos R0))

/-- Abstract seam: an `O(1/r)` bound on `y · f` gives `y · f ≤ K / R0` on the far set. -/
theorem rate_abstract (f : SpatialPoint → ℝ) (R0 K : ℝ) (hR : 0 < R0) (hK : 0 ≤ K)
    (h : ∀ z : SpatialPoint, z ∈ KWEnergyStepC3S8Lean297.farSet R0 → 0 < z 2 →
      z 2 * f z * KWEnergyStepC3S7Lean246.rad z ≤ K) :
    ∀ z : SpatialPoint, z ∈ KWEnergyStepC3S8Lean297.farSet R0 → 0 < z 2 → z 2 * f z ≤ K / R0 := by
  intro z hz hz2
  have hr : R0 < KWEnergyStepC3S7Lean246.rad z := hz
  have hrpos : 0 < KWEnergyStepC3S7Lean246.rad z := lt_trans hR hr
  have h1 : z 2 * f z ≤ K / KWEnergyStepC3S7Lean246.rad z := by
    rw [le_div_iff₀ hrpos]; exact h z hz hz2
  exact le_trans h1 (div_le_div_of_nonneg_left hK hR hr.le)

/-- **(b)** The written E-P6 rate gives `FarDecay d R0 (K / R0)`. -/
theorem farDecay_of_EP6 (d : KWTargetApproximation.Data) (R0 K : ℝ) (hE : EP6Rate d R0 K) :
    AEAbsorb365.FarDecay d R0 (K / R0) :=
  rate_abstract (AEAbsorb365.bgDiff d) R0 K hE.1 (K_nonneg d R0 K hE) hE.2

/-- **(c)** `Bg2Meas399.aeAbsorb_of_farDecay` (:128) with `hD`, `hη` supplied from `EP6Rate`. -/
theorem aeAbsorb_of_EP6 (d : KWTargetApproximation.Data) (R0 C2 K : ℝ) (hE : EP6Rate d R0 K)
    (hC2 : 0 ≤ C2) (hconst : 4 * C2 * (K / R0) ≤ 1) : AEAbsorb d R0 C2 :=
  Bg2Meas399.aeAbsorb_of_farDecay d R0 C2 (K / R0) (farDecay_of_EP6 d R0 K hE)
    (div_nonneg (K_nonneg d R0 K hE) hE.1.le) hC2 hconst

/-- **(c)** `Bg2Meas399.endHyp_H2_of_farDecay` (:134) with `hD`, `hη` supplied from `EP6Rate`. -/
theorem endHyp_H2_of_EP6 (d : KWTargetApproximation.Data) (R0 C2 K : ℝ) (hMW : MW43 C2)
    (hE : EP6Rate d R0 K) (hconst : 4 * C2 * (K / R0) ≤ 1) :
    KWEnergyStepC3S8Lean297.EndHyp d H2 R0 C2 :=
  Bg2Meas399.endHyp_H2_of_farDecay d R0 C2 (K / R0) hMW (farDecay_of_EP6 d R0 K hE)
    (div_nonneg (K_nonneg d R0 K hE) hE.1.le) hconst

/-- **(c)** `Bg2Meas399.S8Concl_of_MW43_farDecay` (:140) with `hD`, `hη` supplied from `EP6Rate`. -/
theorem S8Concl_of_MW43_EP6 (d : KWTargetApproximation.Data) (R0 C2 K : ℝ) (hMW : MW43 C2)
    (hE : EP6Rate d R0 K) (hconst : 4 * C2 * (K / R0) ≤ 1) :
    KWEnergyStepC3S8Lean297.S8Concl d R0 (2 * C2) :=
  Bg2Meas399.S8Concl_of_MW43_farDecay d R0 C2 (K / R0) hMW (farDecay_of_EP6 d R0 K hE)
    (div_nonneg (K_nonneg d R0 K hE) hE.1.le) hconst

/-- The 399 export (:140) with `hη` discharged: binders `MW43`, `FarDecay`, `4 * C2 * η ≤ 1`. -/
theorem S8Concl_of_MW43_farDecay' (d : KWTargetApproximation.Data) (R0 C2 η : ℝ) (hMW : MW43 C2)
    (hD : AEAbsorb365.FarDecay d R0 η) (hconst : 4 * C2 * η ≤ 1) :
    KWEnergyStepC3S8Lean297.S8Concl d R0 (2 * C2) :=
  Bg2Meas399.S8Concl_of_MW43_farDecay d R0 C2 η hMW hD (eta_nonneg_of_farDecay d R0 η hD) hconst

end KWEnergyStepC3H2Model315.FarDecay408

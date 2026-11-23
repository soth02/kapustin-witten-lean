import HLoc253

/-!
# Job energy-stepc3-wdnorm-lean-265 (ENERGY-STEPC3-WDNORM-Lean): normalize-corrected `WD'`

Row-order anchor (stated explicitly): `KWA3StaticTimeSplit.normalize r = ![r 7, r 0, r 1, r 2, -r 6, r 5, -r 4, r 3]`
(A3StaticTimeSplit.lean:17-18). `KWE3HExt146.Hpt d v z = pack (normalize (orderedRows ...))` (E3HExt146.lean:27,
A3StaticSlices.lean:120-123), so output row `r` of `Hpt` is paired here with row `r` of `normalize (H0Rows w z)`,
i.e. with `H0Rows` row `σ r`, `σ = [7,0,1,2,6,5,4,3]` with signs `[+,+,+,+,-,+,-,+]`.

* `WDn d θ w z := rotOut (θ z) (Hpt d (gaugeInv (-θ) w) z) - normalize (H0Rows w z)` (253 `WD` left unchanged).
* `T4n`: `normalize (H0Rows (gaugeInv θ v)) = T_g⁻¹ Hpt v - WDn (gaugeInv θ v)` row by row (proved).
* `normalize_sq` (identity (2)): `Σ |normalize r|² = Σ |r|²` (proved).
* `pt_stripN`, `AOTyped_of_rowsN`: `AOTyped d` from H-θ and `HAOn` (the H-AO row with `WDn`) (proved).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3WDNorm265

open MeasureTheory Set Filter

/-- **WD' (normalize-corrected)**: `T_g⁻¹ H T_g w − normalize (H₀ w)`, `rotOut` on the Lie index only. -/
noncomputable def WDn (d : KWTargetApproximation.Data) (θ : KWA3StaticSlices.SpatialPoint → ℝ)
    (w : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) : Fin 8 → Fin 3 → ℝ :=
  fun r k => KWEnergyStepC3AOTyped253.rotOut (θ z)
      (KWE3HExt146.Hpt d (KWLeafO112.gaugeInv (fun z => -θ z) w) z) r k -
    KWA3StaticTimeSplit.normalize (KWLeafO112.H0Rows w z) r k

/-- Row-order anchor, compiled: the permutation used by `WDn`. -/
theorem normalize_rows (x : Fin 8 → Fin 3 → ℝ) :
    KWA3StaticTimeSplit.normalize x = ![x 7, x 0, x 1, x 2, -x 6, x 5, -x 4, x 3] := rfl

/-- Relation to the 253 `WD` (normalize dropped there): `WDn = WD + H0Rows − normalize H0Rows`. -/
theorem WDn_eq_WD (d : KWTargetApproximation.Data) (θ : KWA3StaticSlices.SpatialPoint → ℝ)
    (w : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) (r : Fin 8) (k : Fin 3) :
    WDn d θ w z r k = KWEnergyStepC3AOTyped253.WD d θ w z r k + KWLeafO112.H0Rows w z r k -
      KWA3StaticTimeSplit.normalize (KWLeafO112.H0Rows w z) r k := by
  unfold WDn KWEnergyStepC3AOTyped253.WD; ring

/-- **T4n**: `normalize (H₀ (gaugeInv θ v)) = T_g⁻¹ (Hpt d v) − WDn (gaugeInv θ v)`, row by row. -/
theorem T4n (d : KWTargetApproximation.Data) (θ : KWA3StaticSlices.SpatialPoint → ℝ)
    (v : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) (r : Fin 8) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (KWLeafO112.H0Rows (KWLeafO112.gaugeInv θ v) z) r k =
      KWEnergyStepC3AOTyped253.rotOut (θ z) (KWE3HExt146.Hpt d v z) r k -
        WDn d θ (KWLeafO112.gaugeInv θ v) z r k := by
  unfold WDn
  rw [KWLeafO134.gauge_neg]
  ring

/-- **Identity (2)**: `normalize` is a signed permutation, so it preserves the 24-entry square sum. -/
theorem normalize_sq (x : Fin 8 → Fin 3 → ℝ) :
    ∑ r : Fin 8, ∑ k : Fin 3, (KWA3StaticTimeSplit.normalize x r k) ^ 2 =
      ∑ r : Fin 8, ∑ k : Fin 3, (x r k) ^ 2 := by
  simp only [KWA3StaticTimeSplit.normalize, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  ring

/-- `H0Density` through `normalize` (identity (2) at `x = H0Rows w z`). -/
theorem H0Density_normalize (w : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) :
    KWLeafO112.H0Density w z =
      ∑ r : Fin 8, ∑ k : Fin 3, (KWA3StaticTimeSplit.normalize (KWLeafO112.H0Rows w z) r k) ^ 2 := by
  unfold KWLeafO112.H0Density; rw [normalize_sq]

/-- Row H-AO with `WDn`: `|WD' w|² ≤ c² |w|²/y²` on the strip, `2√5 c ≤ 1`. -/
def HAOn (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : KWA3StaticSlices.SpatialPoint → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ 2 * Real.sqrt 5 * c ≤ 1 ∧
    ∀ (w : KWA3StaticSlices.SliceCorrection), KWA3SliceCore.SliceCore w →
      ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD,
        ∑ r : Fin 8, ∑ k : Fin 3, (WDn d θ w z r k) ^ 2 ≤ c ^ 2 * (KWLeafO112.valueDensity w z / z 2 ^ 2)

/-- The split binder with `WDn`: per D1 disk, H-θ ∧ HAOn (H-loc is proved in 253 `HLoc_of_open`). -/
def AOSplitN (d : KWTargetApproximation.Data) : Prop :=
  ∀ D : Set (ℝ × ℝ), KWEnergyStepC3S11Lean245.diskD1 d D →
    ∃ (dD : ℝ) (θ : KWA3StaticSlices.SpatialPoint → ℝ) (L c : ℝ),
      KWEnergyStepC3AOTyped253.HTheta D dD θ L ∧ HAOn d D dD θ c

/-- **pt_strip variant** with `WDn` (identity (2) replaces 253's unpermuted row pairing). -/
theorem pt_stripN (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : KWA3StaticSlices.SpatialPoint → ℝ) (c : ℝ) (hAO : HAOn d D dD θ c)
    (v : KWA3StaticSlices.SliceCorrection) (hw : KWA3SliceCore.SliceCore (KWLeafO112.gaugeInv θ v))
    (t : ℝ) (ht : 0 < t) (z : KWA3StaticSlices.SpatialPoint) (hz : z ∈ KWEnergyStepC3S11Lean245.strip D dD) :
    KWLeafO112.H0Density (KWLeafO112.gaugeInv θ v) z ≤
      (1 + t) * ‖KWE3HExt146.Hpt d v z‖ ^ 2 +
        (1 + 1 / t) * c ^ 2 * KWA3SliceEnergy.spatialDensity (KWLeafO112.gaugeInv θ v) z := by
  have e : KWLeafO112.H0Density (KWLeafO112.gaugeInv θ v) z =
      ∑ r : Fin 8, ∑ k : Fin 3,
        (KWEnergyStepC3AOTyped253.rotOut (θ z) (KWE3HExt146.Hpt d v z) r k -
          WDn d θ (KWLeafO112.gaugeInv θ v) z r k) ^ 2 := by
    rw [H0Density_normalize]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by rw [T4n]
  have h1 : ∑ r : Fin 8, ∑ k : Fin 3,
        (KWEnergyStepC3AOTyped253.rotOut (θ z) (KWE3HExt146.Hpt d v z) r k -
          WDn d θ (KWLeafO112.gaugeInv θ v) z r k) ^ 2 ≤
      ∑ r : Fin 8, ∑ k : Fin 3, ((1 + t) * (KWEnergyStepC3AOTyped253.rotOut (θ z) (KWE3HExt146.Hpt d v z) r k) ^ 2 +
        (1 + 1 / t) * (WDn d θ (KWLeafO112.gaugeInv θ v) z r k) ^ 2) :=
    Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun k _ => KWEnergyStepC3AOTyped253.sq_sub_le t _ _ ht
  have e2 : ∑ r : Fin 8, ∑ k : Fin 3, ((1 + t) * (KWEnergyStepC3AOTyped253.rotOut (θ z) (KWE3HExt146.Hpt d v z) r k) ^ 2 +
        (1 + 1 / t) * (WDn d θ (KWLeafO112.gaugeInv θ v) z r k) ^ 2) =
      (1 + t) * ∑ r : Fin 8, ∑ k : Fin 3, (KWEnergyStepC3AOTyped253.rotOut (θ z) (KWE3HExt146.Hpt d v z) r k) ^ 2 +
        (1 + 1 / t) * ∑ r : Fin 8, ∑ k : Fin 3, (WDn d θ (KWLeafO112.gaugeInv θ v) z r k) ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hW := hAO.2.2 _ hw z hz
  have hH := KWEnergyStepC3AOTyped253.vD_div_le (KWLeafO112.gaugeInv θ v) z
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have ht1 : 0 ≤ 1 + 1 / t := by positivity
  rw [KWEnergyStepC3AOTyped253.rotOut_sq] at e2
  rw [e]
  calc _ ≤ _ := h1
    _ = _ := e2
    _ ≤ (1 + t) * ‖KWE3HExt146.Hpt d v z‖ ^ 2 + (1 + 1 / t) * (c ^ 2 *
          KWA3SliceEnergy.spatialDensity (KWLeafO112.gaugeInv θ v) z) := by
        gcongr
        exact hW.trans (mul_le_mul_of_nonneg_left hH hc2)
    _ = _ := by ring

/-- **`AOTyped d` from H-θ and HAOn** (253 `AOTyped_of_split` integral step, `pt_stripN` for the strip,
253 `HLoc_of_open` off the strip). -/
theorem AOTyped_of_rowsN (d : KWTargetApproximation.Data) (h : AOSplitN d) :
    KWEnergyStepC3S11Lean245.AOTyped d := by
  intro D hD
  obtain ⟨dD, θ, L, c, ⟨hdD, hL0, hθ, hLθ⟩, hAO⟩ := h D hD
  have hloc := KWEnergyStepC3AOTyped253.HLoc_of_open D dD θ
  refine ⟨dD, θ, L, hdD, hL0, hθ, hLθ, fun v hv hm hsupp => ?_⟩
  have hw := KWLeafO134.gauge_core θ hθ v hv
  have hSi := KWPhysConeEnergy.spatialDensity_integrable hw
  have hNi : Integrable (fun z => ‖KWE3HExt146.Hpt d v z‖ ^ 2) KWA3SliceMeasure.spatialMeasure :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hm.1).1 hm
  have hN : ‖hm.toLp (KWE3HExt146.Hpt d v)‖ ^ 2 =
      ∫ z, ‖KWE3HExt146.Hpt d v z‖ ^ 2 ∂KWA3SliceMeasure.spatialMeasure := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with z hz
    rw [hz, real_inner_self_eq_norm_sq]
  have hF : 0 ≤ ∫ z, KWA3SliceEnergy.spatialDensity (KWLeafO112.gaugeInv θ v) z
      ∂KWA3SliceMeasure.spatialMeasure := integral_nonneg (KWA3SliceEnergy.spatialDensity_nonneg _)
  have hpt : ∀ t : ℝ, 0 < t → ∀ z, KWLeafO112.H0Density (KWLeafO112.gaugeInv θ v) z ≤
      (1 + t) * ‖KWE3HExt146.Hpt d v z‖ ^ 2 +
        (1 + 1 / t) * c ^ 2 * KWA3SliceEnergy.spatialDensity (KWLeafO112.gaugeInv θ v) z := by
    intro t ht z
    by_cases hz : z ∈ KWEnergyStepC3S11Lean245.strip D dD
    · exact pt_stripN d D dD θ c hAO v hw t ht z hz
    · rw [hloc v hv hsupp z hz]
      have := KWA3SliceEnergy.spatialDensity_nonneg (KWLeafO112.gaugeInv θ v) z
      positivity
  have hbound : ∀ t : ℝ, 0 < t →
      (∫ z, KWLeafO112.H0Density (KWLeafO112.gaugeInv θ v) z ∂KWA3SliceMeasure.spatialMeasure)
        ≤ (1 + t) * ‖hm.toLp (KWE3HExt146.Hpt d v)‖ ^ 2 + (1 + 1 / t) * c ^ 2 *
          (Real.sqrt (∫ z, KWA3SliceEnergy.spatialDensity (KWLeafO112.gaugeInv θ v) z
            ∂KWA3SliceMeasure.spatialMeasure)) ^ 2 := by
    intro t ht
    rw [Real.sq_sqrt hF, hN]
    have hi : Integrable (fun z => (1 + t) * ‖KWE3HExt146.Hpt d v z‖ ^ 2 +
        (1 + 1 / t) * c ^ 2 * KWA3SliceEnergy.spatialDensity (KWLeafO112.gaugeInv θ v) z)
        KWA3SliceMeasure.spatialMeasure := (hNi.const_mul _).add (hSi.const_mul _)
    calc (∫ z, KWLeafO112.H0Density (KWLeafO112.gaugeInv θ v) z ∂KWA3SliceMeasure.spatialMeasure)
        ≤ ∫ z, ((1 + t) * ‖KWE3HExt146.Hpt d v z‖ ^ 2 +
            (1 + 1 / t) * c ^ 2 * KWA3SliceEnergy.spatialDensity (KWLeafO112.gaugeInv θ v) z)
            ∂KWA3SliceMeasure.spatialMeasure :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => by
              unfold KWLeafO112.H0Density; positivity) hi
            (Eventually.of_forall fun z => hpt t ht z)
      _ = _ := by
          rw [integral_add (hNi.const_mul _) (hSi.const_mul _), integral_const_mul, integral_const_mul]
  have hmain := KWLeafO134.opt_t _ _ _ c (norm_nonneg _) (Real.sqrt_nonneg _) hAO.1 hbound
  have hsq := Real.sqrt_le_sqrt hmain
  rw [Real.sqrt_sq (by have := hAO.1; positivity)] at hsq
  have s5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hc : c ≤ 1 / (2 * Real.sqrt 5) := by
    rw [le_div_iff₀ (by positivity)]; linarith [hAO.2.1]
  refine hsq.trans ?_
  gcongr

/-- Consumer: S11* (245 `P_ordStar`) from H-θ and HAOn. -/
theorem P_ordStar_of_rowsN (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (h : AOSplitN d) (R : ℝ) (hR : 0 ≤ R) : KWEnergyStepC3S11Lean245.P_ordStar d R hR :=
  KWEnergyStepC3S11Lean245.P_ordStar_of_AO d hd hs (AOTyped_of_rowsN d h) R hR

end KWEnergyStepC3WDNorm265

-- First test prints (plan): normalize, H0Rows, Hpt.
#print KWA3StaticTimeSplit.normalize
#print KWLeafO112.H0Rows
#print KWE3HExt146.Hpt
#check @KWEnergyStepC3WDNorm265.WDn
#check @KWEnergyStepC3WDNorm265.normalize_sq
#check @KWEnergyStepC3WDNorm265.AOTyped_of_rowsN
#print axioms KWEnergyStepC3WDNorm265.WDn_eq_WD
#print axioms KWEnergyStepC3WDNorm265.T4n
#print axioms KWEnergyStepC3WDNorm265.normalize_sq
#print axioms KWEnergyStepC3WDNorm265.H0Density_normalize
#print axioms KWEnergyStepC3WDNorm265.pt_stripN
#print axioms KWEnergyStepC3WDNorm265.AOTyped_of_rowsN
#print axioms KWEnergyStepC3WDNorm265.P_ordStar_of_rowsN

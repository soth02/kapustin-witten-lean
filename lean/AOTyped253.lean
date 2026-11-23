import S11Star245

/-!
# Job energy-stepc3-aotyped-lean-253 (ENERGY-STEPC3-AOTYPED-Lean): open the `AOTyped d` binder of 245

`AOTyped d` (245 src/S11Star245.lean:54-64) is split into typed rows over the pinned Lean objects
`KWE3HExt146.Hpt`, `KWLeafO112.H0Rows`, `KWLeafO112.gaugeInv`, `KWLeafO112.rotT`:

* `WD d θ w` is **defined** (no new structure): `W_D w := T_g⁻¹ H T_g w − H₀ w`, `T_g w = gaugeInv (−θ) w`,
  `T_g⁻¹ = I₈ ⊗ R(θ)ᵀ` acting on `OutputValue = EuclideanSpace ℝ (Fin 8 × Fin 3)` by `rotOut`.
* H-T4 (`T4`): `H₀ (gaugeInv θ v) = T_g⁻¹ (Hpt d v) − W_D (gaugeInv θ v)` on the rows — **proved**.
* rotation isometry `rotOut_sq` (pointwise orthogonality of `rotT` after the reindex) — **proved**.
* Hardy slot `vD_div_le`: `|w|²/y² ≤ spatialDensity w` — **proved** (the `(A z i k / z 2)^2` slot).
* H-θ (`HTheta`), H-AO (`HAO`: pointwise `|W_D w|² ≤ c² |w|²/y²` on the strip, `2√5 c ≤ 1`) — named.
* `HLoc`: `H₀ (gaugeInv θ v)` vanishes off the strip when `tsupport v ⊆ strip` — named (first-order locality).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWEnergyStepC3AOTyped253

open MeasureTheory Set Filter

/-- `T_g⁻¹ = I₈ ⊗ R(θ)ᵀ` on the 24 outputs, `OutputValue` reindexed `(r, k) ↦ r k`. -/
noncomputable def rotOut (t : ℝ) (x : KWA3OutputL2.OutputValue) : Fin 8 → Fin 3 → ℝ :=
  fun r => KWLeafO112.rotT t (fun k => x (r, k))

/-- **W_D defined from the pinned objects**: `W_D w = T_g⁻¹ H (T_g w) − H₀ w`. -/
noncomputable def WD (d : KWTargetApproximation.Data) (θ : KWA3StaticSlices.SpatialPoint → ℝ)
    (w : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) : Fin 8 → Fin 3 → ℝ :=
  fun r k => rotOut (θ z) (KWE3HExt146.Hpt d (KWLeafO112.gaugeInv (fun z => -θ z) w) z) r k -
    KWLeafO112.H0Rows w z r k

/-- **H-T4 proved**: `T_g⁻¹ H T_g = H₀ + W_D` on `w = gaugeInv θ v`, row by row. -/
theorem T4 (d : KWTargetApproximation.Data) (θ : KWA3StaticSlices.SpatialPoint → ℝ)
    (v : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) (r : Fin 8) (k : Fin 3) :
    KWLeafO112.H0Rows (KWLeafO112.gaugeInv θ v) z r k =
      rotOut (θ z) (KWE3HExt146.Hpt d v z) r k - WD d θ (KWLeafO112.gaugeInv θ v) z r k := by
  unfold WD
  rw [KWLeafO134.gauge_neg]
  ring

/-- Pointwise orthogonality of `rotT` after the `OutputValue` reindex. -/
theorem rotOut_sq (t : ℝ) (x : KWA3OutputL2.OutputValue) :
    ∑ r : Fin 8, ∑ k : Fin 3, (rotOut t x r k) ^ 2 = ‖x‖ ^ 2 := by
  unfold rotOut
  rw [Finset.sum_congr rfl (fun r _ => KWLeafO134.rotT_sq t (fun k => x (r, k))),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    ← Finset.sum_product']
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- Hardy slot of `fieldSpatialDensity` (roadmap-062/A3SliceEnergy.lean:17-20): `|w|²/y² ≤ spatialDensity w`. -/
theorem vD_div_le (w : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) :
    KWLeafO112.valueDensity w z / z 2 ^ 2 ≤ KWA3SliceEnergy.spatialDensity w z := by
  unfold KWLeafO112.valueDensity KWA3SliceEnergy.spatialDensity KWA3SliceEnergy.fieldSpatialDensity
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [div_pow, div_pow, add_div]
  apply add_le_add <;> apply le_add_of_nonneg_left <;> positivity

/-- Row H-θ (134 R-global-θ): global smooth phase with slope `≤ L` on the strip. -/
def HTheta (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : KWA3StaticSlices.SpatialPoint → ℝ) (L : ℝ) : Prop :=
  0 < dD ∧ 0 ≤ L ∧ ContDiff ℝ (⊤ : ℕ∞) θ ∧
    ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD, ‖fderiv ℝ θ z‖ ≤ L

/-- Row H-AO (081 A_O): `sup y|W_D| ≤ c` on the strip, `√5 c ≤ 1/2`, as a pointwise multiplication bound. -/
def HAO (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : KWA3StaticSlices.SpatialPoint → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ 2 * Real.sqrt 5 * c ≤ 1 ∧
    ∀ (w : KWA3StaticSlices.SliceCorrection), KWA3SliceCore.SliceCore w →
      ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD,
        ∑ r : Fin 8, ∑ k : Fin 3, (WD d θ w z r k) ^ 2 ≤ c ^ 2 * (KWLeafO112.valueDensity w z / z 2 ^ 2)

/-- Row H-loc: `H₀ (gaugeInv θ v)` vanishes off the strip when `tsupport v ⊆ strip` (first-order locality). -/
def HLoc (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : KWA3StaticSlices.SpatialPoint → ℝ) : Prop :=
  ∀ (v : KWA3StaticSlices.SliceCorrection), KWA3SliceCore.SliceCore v →
    tsupport (KWA3SliceCore.sliceValue v) ⊆ KWEnergyStepC3S11Lean245.strip D dD →
      ∀ z ∉ KWEnergyStepC3S11Lean245.strip D dD, KWLeafO112.H0Density (KWLeafO112.gaugeInv θ v) z = 0

/-- The split binder: per D1 disk, H-θ ∧ H-AO ∧ H-loc (H-T4 and the rotation are proved, not assumed). -/
def AOSplit (d : KWTargetApproximation.Data) : Prop :=
  ∀ D : Set (ℝ × ℝ), KWEnergyStepC3S11Lean245.diskD1 d D →
    ∃ (dD : ℝ) (θ : KWA3StaticSlices.SpatialPoint → ℝ) (L c : ℝ),
      HTheta D dD θ L ∧ HAO d D dD θ c ∧ HLoc D dD θ

theorem sq_sub_le (t x y : ℝ) (ht : 0 < t) : (x - y) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 := by
  have h := KWLeafO134.amgm t x (-y) ht
  nlinarith [h]

/-- Pointwise bound on the strip. -/
theorem pt_strip (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : KWA3StaticSlices.SpatialPoint → ℝ) (c : ℝ) (hAO : HAO d D dD θ c)
    (v : KWA3StaticSlices.SliceCorrection) (hw : KWA3SliceCore.SliceCore (KWLeafO112.gaugeInv θ v))
    (t : ℝ) (ht : 0 < t) (z : KWA3StaticSlices.SpatialPoint) (hz : z ∈ KWEnergyStepC3S11Lean245.strip D dD) :
    KWLeafO112.H0Density (KWLeafO112.gaugeInv θ v) z ≤
      (1 + t) * ‖KWE3HExt146.Hpt d v z‖ ^ 2 +
        (1 + 1 / t) * c ^ 2 * KWA3SliceEnergy.spatialDensity (KWLeafO112.gaugeInv θ v) z := by
  have e : KWLeafO112.H0Density (KWLeafO112.gaugeInv θ v) z =
      ∑ r : Fin 8, ∑ k : Fin 3,
        (rotOut (θ z) (KWE3HExt146.Hpt d v z) r k - WD d θ (KWLeafO112.gaugeInv θ v) z r k) ^ 2 := by
    unfold KWLeafO112.H0Density
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by rw [T4]
  have h1 : ∑ r : Fin 8, ∑ k : Fin 3,
        (rotOut (θ z) (KWE3HExt146.Hpt d v z) r k - WD d θ (KWLeafO112.gaugeInv θ v) z r k) ^ 2 ≤
      ∑ r : Fin 8, ∑ k : Fin 3, ((1 + t) * (rotOut (θ z) (KWE3HExt146.Hpt d v z) r k) ^ 2 +
        (1 + 1 / t) * (WD d θ (KWLeafO112.gaugeInv θ v) z r k) ^ 2) :=
    Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun k _ => sq_sub_le t _ _ ht
  have e2 : ∑ r : Fin 8, ∑ k : Fin 3, ((1 + t) * (rotOut (θ z) (KWE3HExt146.Hpt d v z) r k) ^ 2 +
        (1 + 1 / t) * (WD d θ (KWLeafO112.gaugeInv θ v) z r k) ^ 2) =
      (1 + t) * ∑ r : Fin 8, ∑ k : Fin 3, (rotOut (θ z) (KWE3HExt146.Hpt d v z) r k) ^ 2 +
        (1 + 1 / t) * ∑ r : Fin 8, ∑ k : Fin 3, (WD d θ (KWLeafO112.gaugeInv θ v) z r k) ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hW := hAO.2.2 _ hw z hz
  have hH := vD_div_le (KWLeafO112.gaugeInv θ v) z
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have ht1 : 0 ≤ 1 + 1 / t := by positivity
  rw [rotOut_sq] at e2
  rw [e]
  calc _ ≤ _ := h1
    _ = _ := e2
    _ ≤ (1 + t) * ‖KWE3HExt146.Hpt d v z‖ ^ 2 + (1 + 1 / t) * (c ^ 2 *
          KWA3SliceEnergy.spatialDensity (KWLeafO112.gaugeInv θ v) z) := by
        gcongr
        exact hW.trans (mul_le_mul_of_nonneg_left hH hc2)
    _ = _ := by ring

/-- **`AOTyped d` from the split rows** (H-T4, rotation, Hardy slot proved; H-θ, H-AO, H-loc named). -/
theorem AOTyped_of_split (d : KWTargetApproximation.Data) (h : AOSplit d) :
    KWEnergyStepC3S11Lean245.AOTyped d := by
  intro D hD
  obtain ⟨dD, θ, L, c, ⟨hdD, hL0, hθ, hLθ⟩, hAO, hloc⟩ := h D hD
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
    · exact pt_strip d D dD θ c hAO v hw t ht z hz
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

/-- Consumer: S11* (245 `P_ordStar`) from the split rows. -/
theorem P_ordStar_of_split (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (h : AOSplit d) (R : ℝ) (hR : 0 ≤ R) : KWEnergyStepC3S11Lean245.P_ordStar d R hR :=
  KWEnergyStepC3S11Lean245.P_ordStar_of_AO d hd hs (AOTyped_of_split d h) R hR

end KWEnergyStepC3AOTyped253

-- First test (plan): the binder and the Lean types of the pinned objects.
#print KWEnergyStepC3S11Lean245.AOTyped
#check @KWE3HExt146.Hpt
#check @KWLeafO112.gaugeInv
#check @KWLeafO112.rotT
#check @KWLeafO112.H0Rows
#print KWA3OutputL2.OutputValue
#check @KWEnergyStepC3AOTyped253.AOTyped_of_split
#check @KWEnergyStepC3AOTyped253.P_ordStar_of_split
#print axioms KWEnergyStepC3AOTyped253.AOTyped_of_split
#print axioms KWEnergyStepC3AOTyped253.P_ordStar_of_split
#print axioms KWEnergyStepC3AOTyped253.T4

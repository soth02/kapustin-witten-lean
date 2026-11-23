import Bind309
import ReviewP0334R

/-!
# Job energy-stepc3-s10-r3-repair-lean-349 (ENERGY-STEPC3-S10-Lean, repair attempt 3)

Review 324 (K-1) and review 334 (D-2) found that the 309 binding `knotHOut` is un-normalized while the actual
operator `Hpt d v z = pack (normalize (orderedRows ...))` is normalized, so the 309 `KnotAKb` subtracted two row
conventions.  Here the model output is put in the `Hpt` (normalized) row convention:
`knotHOutN p v z := pack (normalize (rowsWith (knotA p) (knotPhi p) v z))`.  The 078 K row is re-proved on this map
through `normalize_pack_norm` (A3StaticTimeSplit.lean:47-49, `‖pack (normalize r)‖ = ‖pack r‖`), and the 083 A_K row
is restated on `knotHOutN` as the one named Prop `KnotAK083N` ([F]: `omega_p(d_p) -> 0`).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S10N349

open MeasureTheory Set KWEnergyStepC3S10Lean298 KWEnergyStepC3S10Bind309

/-- The 110 model rows `H_{1,p,c_p}` (order q01 q02 q03 q12 q13 q23 g S), as a row array. -/
def knotRows (p : ℝ) (v : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) :
    Fin 8 → Fin 3 → ℝ :=
  KWKnotModel110.rowsWith (KWKnotModel110.knotA p) (KWKnotModel110.knotPhi p) v z

/-- **Normalized model output** (`Hpt` row convention): `pack ∘ normalize ∘ knotH`. -/
def knotHOutN (p : ℝ) (v : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) :
    KWA3OutputL2.OutputValue :=
  KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize (knotRows p v z))

/-- The old 309 binding is `pack` of the same rows without `normalize`. -/
theorem knotHOut_eq_pack (p : ℝ) (v : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) :
    knotHOut p v z = KWA3OutputL2.pack (knotRows p v z) := rfl

/-- `‖normalize x‖ = ‖x‖` on the packed carrier: the normalized model has the norm of `knotH`. -/
theorem norm_knotHOutN (p : ℝ) (v : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) :
    ‖knotHOutN p v z‖ = ‖KWKnotModel110.knotH p v z‖ := by
  rw [knotHOutN, KWA3StaticTimeSplit.normalize_pack_norm, ← knotHOut_eq_pack]
  exact norm_knotHOut p v z

/-- `normalize` is additive (it is a signed permutation of rows). -/
theorem normalize_sub (r s : Fin 8 → Fin 3 → ℝ) :
    KWA3StaticTimeSplit.normalize (r - s)
      = KWA3StaticTimeSplit.normalize r - KWA3StaticTimeSplit.normalize s := by
  funext ρ k
  fin_cases ρ <;> simp [KWA3StaticTimeSplit.normalize] <;> ring

/-- **Convention invariance of a same-convention difference**: subtracting two row arrays after `normalize`
has the norm of subtracting them before.  So a difference bound read with both sides in the `Hpt` (normalized)
convention is the same bound as with both sides in the 015/110 `origRows` convention. -/
theorem norm_sub_normalized (r s : Fin 8 → Fin 3 → ℝ) :
    ‖KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize r) - KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize s)‖
      = ‖KWA3OutputL2.pack r - KWA3OutputL2.pack s‖ := by
  have hp : ∀ x y : Fin 8 → Fin 3 → ℝ, KWA3OutputL2.pack x - KWA3OutputL2.pack y = KWA3OutputL2.pack (x - y) :=
    fun x y => rfl
  rw [hp, hp, ← normalize_sub, KWA3StaticTimeSplit.normalize_pack_norm]

/-- Review 334 (f) bridge, pinned by name: `p0 ∘ normalize = id` on rows (ReviewP0334R.lean). -/
theorem p0_bridge (r : Fin 8 → Fin 3 → ℝ) (ρ : Fin 8) (k : Fin 3) :
    KWAngularOperator.p0Map (KWEnergyStepC3S10C2Review334.asValueVec (KWA3StaticTimeSplit.normalize r)) (ρ, k)
      = r ρ k :=
  KWEnergyStepC3S10C2Review334.p0Map_normalize r ρ k

/-- `‖toLp f‖² = ∫ ‖knotH‖²` for the normalized binding. -/
theorem norm_sq_toLp_knotHOutN (p : ℝ) (v : KWA3StaticSlices.SliceCorrection)
    (hk : MemLp (knotHOutN p v) 2 KWA3SliceMeasure.spatialMeasure) :
    ‖hk.toLp (knotHOutN p v)‖ ^ 2
      = ∫ z, ‖KWKnotModel110.knotH p v z‖ ^ 2 ∂KWA3SliceMeasure.spatialMeasure := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hk.coeFn_toLp] with z hz
  rw [real_inner_self_eq_norm_sq, hz, norm_knotHOutN]

/-- **078 K row on the normalized binding** `H1 = toLp ∘ knotHOutN (center d j)`. -/
def KnotModelKbN (d : KWTargetApproximation.Data) (j : Fin 2) (dp K0 : ℝ) : Prop :=
  ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hk : MemLp (knotHOutN (KWTargetApproximation.center d j) v) 2 KWA3SliceMeasure.spatialMeasure),
    tsupport (KWA3SliceCore.sliceValue v) ⊆ knotBall d j dp →
    ‖KWE3JetCarrier121.coreElement v hv‖ ≤ K0 * ‖hk.toLp (knotHOutN (KWTargetApproximation.center d j) v)‖

/-- **083 A_K row on the normalized binding**: both sides in the `Hpt` row convention. -/
def KnotAKbN (d : KWTargetApproximation.Data) (j : Fin 2) (dp K0 : ℝ) : Prop :=
  ∃ Calg om : ℝ, 0 ≤ Calg ∧ 0 ≤ om ∧ K0 * Calg * om < 1 / 2 ∧
    ∀ (v : KWA3StaticSlices.SliceCorrection) (_hv : KWA3SliceCore.SliceCore v)
      (hm : MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
      tsupport (KWA3SliceCore.sliceValue v) ⊆ knotBall d j dp →
      ∃ hk : MemLp (knotHOutN (KWTargetApproximation.center d j) v) 2 KWA3SliceMeasure.spatialMeasure,
        ‖hm.toLp (KWE3HExt146.Hpt d v) - hk.toLp (knotHOutN (KWTargetApproximation.center d j) v)‖
          ≤ Calg * om * yNorm v

/-- **Named Prop [F] (083 A_K on `knotHOutN`, written import)**: guards of the consumer `P_knot_of_083N`
(`ValidData d`) carried on the binder; for every model constant `K0 > 0` a knot radius `d_p ∈ (0, a/2)` makes the
normalized-convention perturbation absorbable (`ω_p(d_p) → 0`). -/
def KnotAK083N (d : KWTargetApproximation.Data) : Prop :=
  KWTargetApproximation.ValidData d →
    ∀ K0 : ℝ, 0 < K0 → ∀ j : Fin 2, ∃ dp : ℝ, 0 < dp ∧ dp < d.a / 2 ∧ KnotAKbN d j dp K0

/-- **078 K row PROVED on the normalized binding** from accepted 110 `knot_model_match_actual110`,
`K0 = sqrt (1 + 8 CZ)`, through `‖normalize x‖ = ‖x‖`. -/
theorem knotModelKbN_of_110 (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d) :
    ∃ K0 : ℝ, 0 < K0 ∧ ∀ (j : Fin 2) (dp : ℝ), KnotModelKbN d j dp K0 := by
  obtain ⟨CZ, hCZ, h⟩ := KWKnotModel110.knot_model_match_actual110
  have h1 : (0 : ℝ) < 1 + 8 * CZ := by linarith
  refine ⟨Real.sqrt (1 + 8 * CZ), Real.sqrt_pos.2 h1, fun j dp v hv hk _ => ?_⟩
  obtain ⟨-, -, -, hB, -⟩ := h d.a (KWTargetApproximation.center d j) hd.1 (center_cases d j) v hv
  have e2 : ‖KWE3JetCarrier121.coreElement v hv‖ ^ 2
      ≤ (Real.sqrt (1 + 8 * CZ) * ‖hk.toLp (knotHOutN (KWTargetApproximation.center d j) v)‖) ^ 2 := by
    rw [KWE3JetCarrier121.coreElement_norm_sq, mul_pow, Real.sq_sqrt h1.le, norm_sq_toLp_knotHOutN]
    exact hB
  have e3 := Real.sqrt_le_sqrt e2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at e3

/-- Absorption on the normalized binding (298/309 algebra). -/
theorem absorbN (d : KWTargetApproximation.Data) (j : Fin 2) (dp K0 : ℝ) (hK0 : 0 < K0)
    (hK : KnotModelKbN d j dp K0) (hA : KnotAKbN d j dp K0)
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hm : MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure)
    (hs : tsupport (KWA3SliceCore.sliceValue v) ⊆ knotBall d j dp) :
    ‖KWE3JetCarrier121.coreElement v hv‖ ≤ 2 * K0 * ‖hm.toLp (KWE3HExt146.Hpt d v)‖ := by
  obtain ⟨C, om, hC, hom, hsmall, hAK⟩ := hA
  obtain ⟨hk, hb⟩ := hAK v hv hm hs
  set E := ‖KWE3JetCarrier121.coreElement v hv‖ with hE
  set X := hm.toLp (KWE3HExt146.Hpt d v)
  set Y := hk.toLp (knotHOutN (KWTargetApproximation.center d j) v)
  have h1 : E ≤ K0 * ‖Y‖ := hK v hv hk hs
  have h2 : ‖Y‖ ≤ ‖X‖ + ‖X - Y‖ := by
    have := norm_sub_norm_le Y X
    rw [norm_sub_rev] at this
    linarith
  have h3 : ‖X - Y‖ ≤ C * om * E :=
    hb.trans (mul_le_mul_of_nonneg_left (yNorm_le v hv) (mul_nonneg hC hom))
  have h4 : K0 * (C * om * E) ≤ 1 / 2 * E := by
    have e : K0 * (C * om * E) = (K0 * C * om) * E := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)
  have h5 : K0 * ‖Y‖ ≤ K0 * ‖X‖ + K0 * (C * om * E) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left h3 _)) hK0.le
  linarith

/-- **S10 from [F] on the normalized binding**: 078 K discharged in Lean (110), 083 A_K on `knotHOutN` the one
named written Prop. -/
theorem P_knot_of_083N (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (_hs : KWMinimumTarget.ScalarData d) (hAK : KnotAK083N d) : P_knot d := by
  obtain ⟨K0, hK0, hK⟩ := knotModelKbN_of_110 d hd
  intro j
  obtain ⟨dp, hdp, hdpa, hA⟩ := hAK hd K0 hK0 j
  exact ⟨dp, K0, hdp, hdpa, hK0, fun v hv hm hs => absorbN d j dp K0 hK0 (hK j dp) hA v hv hm hs⟩

end KWEnergyStepC3S10N349

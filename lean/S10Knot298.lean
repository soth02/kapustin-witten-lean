import Split228
import LeafOGauge134

/-!
# Job energy-stepc3-s10-lean-298 (ENERGY-STEPC3-S10-Lean): Lean twin of StepC3 leaf S10 (P_knot, route B)

`P_knot d` is 239 PROOF.md row S10 (accepted as written, 239 REVIEW accepted_scope (a)), with
`knotBall`/`Rp` from 239 row I3.  It is proved from one named hypothesis `KnotSuppliers d` carrying,
per knot `j`, the 078 model estimate (`KnotModelK`: `‖w‖_E3 ≤ K0 ‖H_{1,p} w‖₂`) and the 083 accepted
A_K row (`KnotAK`: `‖(H - H_{1,p}) w‖₂ ≤ C_alg ω_p(d_p) ‖w/y‖₂` with `K0 C_alg ω_p(d_p) < 1/2`,
`d_p ∈ (0, a/2)`).  The model operator `H1` is an abstract map inside the hypothesis (route B: the knot
transport `T_p` is not typed, 239 row T3).  The Hardy step `‖w/y‖₂ ≤ ‖w‖_E3` is proved here from the
accepted core integrability (opus-lean-008 `spatialDensity_integrable`).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S10Lean298

open MeasureTheory Set

/-- 239 row I3: distance to the knot point `(center d j, 0, 0)`. -/
def Rp (d : KWTargetApproximation.Data) (j : Fin 2) (z : KWA3StaticSlices.SpatialPoint) : ℝ :=
  Real.sqrt ((z 0 - KWTargetApproximation.center d j) ^ 2 + z 1 ^ 2 + z 2 ^ 2)

/-- 239 row I3: the knot ball `{R_p < δ}`. -/
def knotBall (d : KWTargetApproximation.Data) (j : Fin 2) (δ : ℝ) : Set KWA3StaticSlices.SpatialPoint :=
  setOf (fun z : KWA3StaticSlices.SpatialPoint => Rp d j z < δ)

/-- **S10 `P_knot`** (239 PROOF.md row S10, accepted as written). -/
def P_knot (d : KWTargetApproximation.Data) : Prop :=
  ∀ j : Fin 2, ∃ dp K0 : ℝ, 0 < dp ∧ dp < d.a / 2 ∧ 0 < K0 ∧
    ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
      (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
      tsupport (KWA3SliceCore.sliceValue v) ⊆ knotBall d j dp →
      ‖KWE3JetCarrier121.coreElement v hv‖ ≤ 2 * K0 * ‖hm.toLp (KWE3HExt146.Hpt d v)‖

/-- Hardy density `|w/y|²` (the `/ z 2` part of `fieldSpatialDensity`, both real components). -/
def yDensity (v : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) : ℝ :=
  ∑ i : Fin 4, ∑ k : Fin 3, ((v.1 z i k / z 2) ^ 2 + (v.2 z i k / z 2) ^ 2)

/-- `‖w/y‖₂`. -/
def yNorm (v : KWA3StaticSlices.SliceCorrection) : ℝ :=
  Real.sqrt (∫ z, yDensity v z ∂KWA3SliceMeasure.spatialMeasure)

/-- **078 K (model coercivity)**: `‖w‖_E3 ≤ K0 ‖H_{1,p} w‖₂` on the knot ball, `H1` the model operator. -/
def KnotModelK (d : KWTargetApproximation.Data) (j : Fin 2) (dp K0 : ℝ)
    (H1 : KWA3StaticSlices.SliceCorrection → KWE3HExt146.OutL2) : Prop :=
  ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v),
    tsupport (KWA3SliceCore.sliceValue v) ⊆ knotBall d j dp →
    ‖KWE3JetCarrier121.coreElement v hv‖ ≤ K0 * ‖H1 v‖

/-- **083 A_K** (accepted_claim, 083 REVIEW:27-30): `‖(H - H_{1,p}) w‖₂ ≤ C_alg ω_p(d_p) ‖w/y‖₂`
with `K0 · C_alg · ω_p(d_p) < 1/2`. -/
def KnotAK (d : KWTargetApproximation.Data) (j : Fin 2) (dp K0 : ℝ)
    (H1 : KWA3StaticSlices.SliceCorrection → KWE3HExt146.OutL2) : Prop :=
  ∃ Calg om : ℝ, 0 ≤ Calg ∧ 0 ≤ om ∧ K0 * Calg * om < 1 / 2 ∧
    ∀ (v : KWA3StaticSlices.SliceCorrection) (_hv : KWA3SliceCore.SliceCore v)
      (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
      tsupport (KWA3SliceCore.sliceValue v) ⊆ knotBall d j dp →
      ‖hm.toLp (KWE3HExt146.Hpt d v) - H1 v‖ ≤ Calg * om * yNorm v

/-- **Named hypothesis** (078 K0 and model, 083 A_K with its `d_p ∈ (0, a/2)`), per knot. -/
def KnotSuppliers (d : KWTargetApproximation.Data) : Prop :=
  ∀ j : Fin 2, ∃ (dp K0 : ℝ) (H1 : KWA3StaticSlices.SliceCorrection → KWE3HExt146.OutL2),
    0 < dp ∧ dp < d.a / 2 ∧ 0 < K0 ∧ KnotModelK d j dp K0 H1 ∧ KnotAK d j dp K0 H1

theorem yDensity_nonneg (v : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) :
    0 ≤ yDensity v z := by
  unfold yDensity
  positivity

theorem yDensity_le (v : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) :
    yDensity v z ≤ KWA3SliceEnergy.spatialDensity v z := by
  unfold yDensity KWA3SliceEnergy.spatialDensity KWA3SliceEnergy.fieldSpatialDensity
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  apply add_le_add <;> exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Hardy row (derivable in Lean): `‖w/y‖₂ ≤ ‖w‖_E3`, from accepted 121 `coreElement_norm_sq` and
opus-lean-008 `spatialDensity_integrable`. -/
theorem yNorm_le (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v) :
    yNorm v ≤ ‖KWE3JetCarrier121.coreElement v hv‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (KWE3JetCarrier121.coreElement v hv)),
    KWE3JetCarrier121.coreElement_norm_sq]
  unfold yNorm
  apply Real.sqrt_le_sqrt
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall (yDensity_nonneg v))
    (KWPhysConeEnergy.spatialDensity_integrable hv) (Filter.Eventually.of_forall (yDensity_le v))

/-- **S10 proved** from the named 078/083 hypothesis (guarded as in 239). -/
theorem P_knot_of_suppliers (d : KWTargetApproximation.Data)
    (_hd : KWTargetApproximation.ValidData d) (_hs : KWMinimumTarget.ScalarData d)
    (h : KnotSuppliers d) : P_knot d := by
  intro j
  obtain ⟨dp, K0, H1, hdp, hdpa, hK0, hK, C, om, hC, hom, hsmall, hAK⟩ := h j
  refine ⟨dp, K0, hdp, hdpa, hK0, fun v hv hm hs => ?_⟩
  set E := ‖KWE3JetCarrier121.coreElement v hv‖ with hE
  set X := hm.toLp (KWE3HExt146.Hpt d v)
  have h1 : E ≤ K0 * ‖H1 v‖ := hK v hv hs
  have h2 : ‖H1 v‖ ≤ ‖X‖ + ‖X - H1 v‖ := by
    have := norm_sub_norm_le (H1 v) X
    rw [norm_sub_rev] at this
    linarith
  have h3 : ‖X - H1 v‖ ≤ C * om * E :=
    (hAK v hv hm hs).trans (mul_le_mul_of_nonneg_left (yNorm_le v hv) (mul_nonneg hC hom))
  have h4 : K0 * (C * om * E) ≤ 1 / 2 * E := by
    have e : K0 * (C * om * E) = (K0 * C * om) * E := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)
  have h5 : K0 * ‖H1 v‖ ≤ K0 * ‖X‖ + K0 * (C * om * E) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left h3 _)) hK0.le
  linarith

end KWEnergyStepC3S10Lean298

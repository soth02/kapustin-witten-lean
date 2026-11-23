import S10Knot298
import KnotMatch110

/-!
# Job energy-stepc3-s10-knoth-bind-repair-lean-309 (ENERGY-STEPC3-S10-Lean, repair attempt 2)

Review 298 (REVIEW.md:36-37, R1') found that `KnotSuppliers` left the model operator `H1` free, and
its RC1 converse showed `KnotSuppliers d ↔ P_knot d`.  Here `H1` is bound to the accepted 110 model:
`H1 v := toLp (knotHOut (center d j) v)`, where `knotHOut` reindexes 110 `knotH p v z : OrigVec` into
`OutputValue` (both `EuclideanSpace ℝ (Fin 8 × Fin 3)`), and the Lp packaging is carried by a `MemLp`
witness.  The 078 K row on this fixed map is PROVED from 110 `knot_model_match_actual110` (whose
036 estimate is discharged in accepted Lean), with `K0 = sqrt (1 + 8 CZ)`.  The only named Prop is the
083 A_K row on the fixed map (`KnotAK083`, written import).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S10Bind309

open MeasureTheory Set KWEnergyStepC3S10Lean298

/-- Reindex of the 110 model output `knotH p v z : OrigVec` into the actual output space. -/
def knotHOut (p : ℝ) (v : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) :
    KWA3OutputL2.OutputValue :=
  (WithLp.equiv 2 _).symm (fun q : Fin 8 × Fin 3 => KWKnotModel110.knotH p v z q)

theorem norm_knotHOut (p : ℝ) (v : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) :
    ‖knotHOut p v z‖ = ‖KWKnotModel110.knotH p v z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  rfl

/-- The knot centers are `±a` (the 110 hypothesis `p = a ∨ p = -a`). -/
theorem center_cases (d : KWTargetApproximation.Data) (j : Fin 2) :
    KWTargetApproximation.center d j = d.a ∨ KWTargetApproximation.center d j = -d.a := by
  unfold KWTargetApproximation.center
  split_ifs <;> simp

/-- **078 K row on the bound map** (`H1 = toLp ∘ knotHOut (center d j)` on its L2 domain). -/
def KnotModelKb (d : KWTargetApproximation.Data) (j : Fin 2) (dp K0 : ℝ) : Prop :=
  ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hk : MemLp (knotHOut (KWTargetApproximation.center d j) v) 2 KWA3SliceMeasure.spatialMeasure),
    tsupport (KWA3SliceCore.sliceValue v) ⊆ knotBall d j dp →
    ‖KWE3JetCarrier121.coreElement v hv‖ ≤ K0 * ‖hk.toLp (knotHOut (KWTargetApproximation.center d j) v)‖

/-- **083 A_K row on the bound map**: `(H - H_{1,p}) w ∈ L2` with
`‖(H - H_{1,p}) w‖₂ ≤ C_alg ω_p(d_p) ‖w/y‖₂` and `K0 C_alg ω_p(d_p) < 1/2`. -/
def KnotAKb (d : KWTargetApproximation.Data) (j : Fin 2) (dp K0 : ℝ) : Prop :=
  ∃ Calg om : ℝ, 0 ≤ Calg ∧ 0 ≤ om ∧ K0 * Calg * om < 1 / 2 ∧
    ∀ (v : KWA3StaticSlices.SliceCorrection) (_hv : KWA3SliceCore.SliceCore v)
      (hm : MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
      tsupport (KWA3SliceCore.sliceValue v) ⊆ knotBall d j dp →
      ∃ hk : MemLp (knotHOut (KWTargetApproximation.center d j) v) 2 KWA3SliceMeasure.spatialMeasure,
        ‖hm.toLp (KWE3HExt146.Hpt d v) - hk.toLp (knotHOut (KWTargetApproximation.center d j) v)‖
          ≤ Calg * om * yNorm v

/-- The 298 named hypothesis with `H1` bound (literal R1' restatement; used for the RC1 re-run). -/
def KnotSuppliersBound (d : KWTargetApproximation.Data) : Prop :=
  ∀ j : Fin 2, ∃ dp K0 : ℝ, 0 < dp ∧ dp < d.a / 2 ∧ 0 < K0 ∧ KnotModelKb d j dp K0 ∧ KnotAKb d j dp K0

/-- **Named Prop (083 A_K, written import)**: for every model constant `K0 > 0` a knot radius
`d_p ∈ (0, a/2)` makes the perturbation absorbable (`ω_p(d_p) → 0`). -/
def KnotAK083 (d : KWTargetApproximation.Data) : Prop :=
  ∀ K0 : ℝ, 0 < K0 → ∀ j : Fin 2, ∃ dp : ℝ, 0 < dp ∧ dp < d.a / 2 ∧ KnotAKb d j dp K0

/-- `‖toLp f‖² = ∫ ‖knotH‖²` for the bound map. -/
theorem norm_sq_toLp_knotHOut (p : ℝ) (v : KWA3StaticSlices.SliceCorrection)
    (hk : MemLp (knotHOut p v) 2 KWA3SliceMeasure.spatialMeasure) :
    ‖hk.toLp (knotHOut p v)‖ ^ 2
      = ∫ z, ‖KWKnotModel110.knotH p v z‖ ^ 2 ∂KWA3SliceMeasure.spatialMeasure := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hk.coeFn_toLp] with z hz
  rw [real_inner_self_eq_norm_sq, hz, norm_knotHOut]

/-- **078 K row PROVED on the bound map** from accepted Lean 110 `knot_model_match_actual110`
(036 discharged), with one constant `K0 = sqrt (1 + 8 CZ)` for both knots and every radius. -/
theorem knotModelKb_of_110 (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d) :
    ∃ K0 : ℝ, 0 < K0 ∧ ∀ (j : Fin 2) (dp : ℝ), KnotModelKb d j dp K0 := by
  obtain ⟨CZ, hCZ, h⟩ := KWKnotModel110.knot_model_match_actual110
  have h1 : (0 : ℝ) < 1 + 8 * CZ := by linarith
  refine ⟨Real.sqrt (1 + 8 * CZ), Real.sqrt_pos.2 h1, fun j dp v hv hk _ => ?_⟩
  obtain ⟨-, -, -, hB, -⟩ := h d.a (KWTargetApproximation.center d j) hd.1 (center_cases d j) v hv
  have e2 : ‖KWE3JetCarrier121.coreElement v hv‖ ^ 2
      ≤ (Real.sqrt (1 + 8 * CZ) * ‖hk.toLp (knotHOut (KWTargetApproximation.center d j) v)‖) ^ 2 := by
    rw [KWE3JetCarrier121.coreElement_norm_sq, mul_pow, Real.sq_sqrt h1.le, norm_sq_toLp_knotHOut]
    exact hB
  have e3 := Real.sqrt_le_sqrt e2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at e3

/-- Absorption on the bound map (298 algebra, `H1` fixed). -/
theorem absorb (d : KWTargetApproximation.Data) (j : Fin 2) (dp K0 : ℝ) (hK0 : 0 < K0)
    (hK : KnotModelKb d j dp K0) (hA : KnotAKb d j dp K0)
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hm : MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure)
    (hs : tsupport (KWA3SliceCore.sliceValue v) ⊆ knotBall d j dp) :
    ‖KWE3JetCarrier121.coreElement v hv‖ ≤ 2 * K0 * ‖hm.toLp (KWE3HExt146.Hpt d v)‖ := by
  obtain ⟨C, om, hC, hom, hsmall, hAK⟩ := hA
  obtain ⟨hk, hb⟩ := hAK v hv hm hs
  set E := ‖KWE3JetCarrier121.coreElement v hv‖ with hE
  set X := hm.toLp (KWE3HExt146.Hpt d v)
  set Y := hk.toLp (knotHOut (KWTargetApproximation.center d j) v)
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

/-- **S10 from the bound rows**: 078 K discharged in Lean (110), 083 A_K the one named written Prop. -/
theorem P_knot_of_083 (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (_hs : KWMinimumTarget.ScalarData d) (hAK : KnotAK083 d) : P_knot d := by
  obtain ⟨K0, hK0, hK⟩ := knotModelKb_of_110 d hd
  intro j
  obtain ⟨dp, hdp, hdpa, hA⟩ := hAK K0 hK0 j
  exact ⟨dp, K0, hdp, hdpa, hK0, fun v hv hm hs => absorb d j dp K0 hK0 (hK j dp) hA v hv hm hs⟩

/-- The literal R1' form: the bound suppliers give S10. -/
theorem P_knot_of_suppliersBound (d : KWTargetApproximation.Data)
    (_hd : KWTargetApproximation.ValidData d) (_hs : KWMinimumTarget.ScalarData d)
    (h : KnotSuppliersBound d) : P_knot d := by
  intro j
  obtain ⟨dp, K0, hdp, hdpa, hK0, hK, hA⟩ := h j
  exact ⟨dp, K0, hdp, hdpa, hK0, fun v hv hm hs => absorb d j dp K0 hK0 hK hA v hv hm hs⟩

/-- 083 row gives the literal bound suppliers (078 row from 110). -/
theorem suppliersBound_of_083 (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hAK : KnotAK083 d) : KnotSuppliersBound d := by
  obtain ⟨K0, hK0, hK⟩ := knotModelKb_of_110 d hd
  intro j
  obtain ⟨dp, hdp, hdpa, hA⟩ := hAK K0 hK0 j
  exact ⟨dp, K0, hdp, hdpa, hK0, hK j dp, hA⟩

/-- R4 binder identity (squared form): for `0 < δ`, `knotBall d j δ` is
`{(z 0 - p)^2 + z 1^2 + z 2^2 < δ^2}` at `p = center d j`, the text of `GDefs252.knotBall p δ`
(GDefs252.lean:51-52). -/
theorem knotBall_eq_sq (d : KWTargetApproximation.Data) (j : Fin 2) (δ : ℝ) (hδ : 0 < δ) :
    knotBall d j δ = {z : KWA3StaticSlices.SpatialPoint |
      (z 0 - KWTargetApproximation.center d j) ^ 2 + z 1 ^ 2 + z 2 ^ 2 < δ ^ 2} := by
  ext z
  simp only [knotBall, Rp, Set.mem_setOf_eq]
  exact Real.sqrt_lt' hδ

end KWEnergyStepC3S10Bind309

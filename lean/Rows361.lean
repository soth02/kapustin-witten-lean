import Seam0361

/-!
# Job energy-stepc3-ak083n-lean-361: card (b)-(c), `P_knot d` from named written rows

* `F012 d` is 012 (F) (FINITE_FACE_ESTIMATE_012.md:56-63) read on `u = d.scalar`, `p = center d j`.
  Written-only (not accepted; 083 REVIEW:36-37).
* `KnotSmall083 d` is the 083 A_K smallness row in the form 352 (b) derives it (PROOF S4-S8), stated on the
  compiled R-SEAM0 field `seamDiff` (background difference acting on the values), with its written premises
  `ValidData d`, `ScalarData d`, `F012 d` in the binder.  Written-only.
* `knotAK083N_of_rows`: the two rows give the literal consumer Prop `KnotAK083N d` (BindN349.lean:96-98)
  through `seam0_fun`; `P_knot_of_rows` feeds `P_knot_of_083N` (BindN349.lean:145-150).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3AK083N361

open MeasureTheory KWA3StaticSlices KWEnergyStepC3S10Lean298 KWEnergyStepC3S10Bind309 KWEnergyStepC3S10N349

/-- `zeta = z - p` in the planar complex coordinate `z = x + i w` of `Point = (x, w, y)`. -/
def zeta (p : ℝ) (q : KWCoordinateLaplacian.Point) : ℂ := ⟨q.1 - p, q.2.1⟩

/-- Planar complex coordinate `z = x + i w`. -/
def zc (q : KWCoordinateLaplacian.Point) : ℂ := ⟨q.1, q.2.1⟩

/-- `R_p = (|zeta|^2 + y^2)^(1/2)`. -/
def Rp (p : ℝ) (q : KWCoordinateLaplacian.Point) : ℝ := Real.sqrt (Complex.normSq (zeta p q) + q.2.2 ^ 2)

/-- **Named Prop [F] (012:56-63)** on `u = d.scalar` at both centers:
`sup_{0<R_p<δ, y>0} |u - log|q_p| - log(y R_p)| -> 0`, `q_p = P/zeta`, `P = z^2 - a^2`.
The supremum is taken off the line `zeta = 0` (where `q_p` is a quotient by zero). -/
def F012 (d : KWTargetApproximation.Data) : Prop :=
  ∀ j : Fin 2, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ q : KWCoordinateLaplacian.Point, 0 < q.2.2 →
    zeta (KWTargetApproximation.center d j) q ≠ 0 → Rp (KWTargetApproximation.center d j) q < δ →
      |d.scalar q - Real.log ‖(zc q ^ 2 - (d.a : ℂ) ^ 2) / zeta (KWTargetApproximation.center d j) q‖
        - Real.log (q.2.2 * Rp (KWTargetApproximation.center d j) q)| ≤ ε

/-- The 083 smallness at one knot radius, on the R-SEAM0 field (the background difference times the values). -/
def SeamSmall (d : KWTargetApproximation.Data) (j : Fin 2) (dp K0 : ℝ) : Prop :=
  ∃ Calg om : ℝ, 0 ≤ Calg ∧ 0 ≤ om ∧ K0 * Calg * om < 1 / 2 ∧
    ∀ (v : SliceCorrection) (_hv : KWA3SliceCore.SliceCore v)
      (_hm : MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
      tsupport (KWA3SliceCore.sliceValue v) ⊆ knotBall d j dp →
      ∃ hδ : MemLp (seamDiff d (KWTargetApproximation.center d j) v) 2 KWA3SliceMeasure.spatialMeasure,
        ‖hδ.toLp (seamDiff d (KWTargetApproximation.center d j) v)‖ ≤ Calg * om * yNorm v

/-- **Named Prop (the 083 row, 352 (b))**: from `[VD]`, `[SD]` and `[F_d]`, for every model constant `K0 > 0`
a knot radius `d_p ∈ (0, a/2)` makes the R-SEAM0 field absorbable. -/
def KnotSmall083 (d : KWTargetApproximation.Data) : Prop :=
  KWTargetApproximation.ValidData d → KWMinimumTarget.ScalarData d → F012 d →
    ∀ K0 : ℝ, 0 < K0 → ∀ j : Fin 2, ∃ dp : ℝ, 0 < dp ∧ dp < d.a / 2 ∧ SeamSmall d j dp K0

/-- The knot model is the actual operator minus the R-SEAM0 field. -/
theorem knotHOutN_eq (d : KWTargetApproximation.Data) (p : ℝ) (v : SliceCorrection) :
    knotHOutN p v = KWE3HExt146.Hpt d v - seamDiff d p v := by
  rw [← seam0_fun d p v, sub_sub_cancel]

/-- One radius: the R-SEAM0 row gives the consumer row `KnotAKbN`. -/
theorem knotAKbN_of_seamSmall (d : KWTargetApproximation.Data) (j : Fin 2) (dp K0 : ℝ)
    (h : SeamSmall d j dp K0) : KnotAKbN d j dp K0 := by
  obtain ⟨C, om, hC, hom, hsm, hb⟩ := h
  refine ⟨C, om, hC, hom, hsm, fun v hv hm hs => ?_⟩
  obtain ⟨hδ, hn⟩ := hb v hv hm hs
  have hk : MemLp (knotHOutN (KWTargetApproximation.center d j) v) 2 KWA3SliceMeasure.spatialMeasure := by
    rw [knotHOutN_eq d]; exact hm.sub hδ
  refine ⟨hk, ?_⟩
  rw [← MemLp.toLp_sub hm hk,
    MemLp.toLp_congr (hm.sub hk) hδ (Filter.Eventually.of_forall (fun z => seam0 d _ v z))]
  exact hn

/-- **Card (b)**: the named rows give the literal `KnotAK083N d`. -/
theorem knotAK083N_of_rows (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (hF : F012 d) (hK : KnotSmall083 d) : KnotAK083N d := by
  intro hd K0 hK0 j
  obtain ⟨dp, hdp, hdpa, hS⟩ := hK hd hs hF K0 hK0 j
  exact ⟨dp, hdp, hdpa, knotAKbN_of_seamSmall d j dp K0 hS⟩

/-- **Card (b), consumer**: `ValidData d -> ScalarData d -> F012 d -> KnotSmall083 d -> P_knot d`. -/
theorem P_knot_of_rows (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (hF : F012 d) (hK : KnotSmall083 d) : P_knot d :=
  P_knot_of_083N d hd hs (knotAK083N_of_rows d hs hF hK)

end KWEnergyStepC3AK083N361

import S8Stmt297

/-!
# Job energy-stepc3-s8-lean-297: S8 (084 E) reduced to one named end-estimate Prop

084 REVIEW accepted_claim (lines 28-36): E-model `‖w‖_E3 ≤ C_2 ‖H_2 w‖_2`, A_E `H - H_2 = M(dA,dΦ)` decaying like
`1/r`, `R_0 = max(r_1, 4 C_2 (53 A R_* + 10a))`, `C_E = 2 C_2`.  The model operator `H_2` has no Lean object at the
pins (it is the 011 eq. (4)/(5) slot map at `(U_2, f_2)`), so it is existentially bound inside the named Prop
`EndEst`, which states the two 084 inputs (model bound; A_E absorbed at radius `R_0`) on the far region only.
The absorption step `‖w‖ ≤ C_2(‖Hw‖ + ‖(H-H_2)w‖) ≤ C_2‖Hw‖ + ‖w‖/2` is proved here in Lean (`S8_of_EndEst`).
`EndEst_of_S8Concl` shows the named Prop is no stronger than the S8 body (take `H_2 := Hpt d`).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S8Lean297

open MeasureTheory

/-- 084 E inputs at radius `R0` for a model map `H2`: on every far core field with `Hpt d v ∈ L²`, `H2 v ∈ L²`,
the model bound `‖w‖_E3 ≤ C2 ‖H2 w‖` (E-model) and the A_E absorption `C2 ‖(H - H2) w‖ ≤ ‖w‖_E3 / 2`. -/
def EndHyp (d : KWTargetApproximation.Data)
    (H2 : KWA3StaticSlices.SliceCorrection → KWA3StaticSlices.SpatialPoint → KWA3OutputL2.OutputValue)
    (R0 C2 : ℝ) : Prop :=
  ∀ R : ℝ, R0 ≤ R → ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hm : MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
    tsupport (KWA3SliceCore.sliceValue v) ⊆ farSet R →
      ∃ hm2 : MemLp (H2 v) 2 KWA3SliceMeasure.spatialMeasure,
        ‖KWE3JetCarrier121.coreElement v hv‖ ≤ C2 * ‖hm2.toLp (H2 v)‖ ∧
        C2 * ‖hm.toLp (KWE3HExt146.Hpt d v) - hm2.toLp (H2 v)‖ ≤ ‖KWE3JetCarrier121.coreElement v hv‖ / 2

/-- **Named end-estimate Prop [H-E] (084 E-model + A_E).** -/
def EndEst (d : KWTargetApproximation.Data) : Prop :=
  ∃ (R0 C2 : ℝ) (H2 : KWA3StaticSlices.SliceCorrection → KWA3StaticSlices.SpatialPoint → KWA3OutputL2.OutputValue),
    0 ≤ C2 ∧ EndHyp d H2 R0 C2

/-- Real absorption step (084 final combination). -/
theorem absorb {x a b e c : ℝ} (hc : 0 ≤ c) (h1 : x ≤ c * b) (h2 : b ≤ a + e) (h3 : c * e ≤ x / 2) :
    x ≤ 2 * c * a := by
  have h4 : c * b ≤ c * (a + e) := mul_le_mul_of_nonneg_left h2 hc
  nlinarith

/-- Triangle step in any normed group: `‖B‖ ≤ ‖A‖ + ‖A - B‖`. -/
theorem norm_le_add_sub {E : Type*} [SeminormedAddCommGroup E] (A B : E) : ‖B‖ ≤ ‖A‖ + ‖A - B‖ := by
  have h := norm_sub_le A (A - B)
  rwa [sub_sub_cancel] at h

/-- **Reduction (proved).** The 084 inputs at `(R0, C2)` give S8 at `R0` with `C_E = 2 C2`. -/
theorem S8Concl_of_EndHyp (d : KWTargetApproximation.Data)
    (H2 : KWA3StaticSlices.SliceCorrection → KWA3StaticSlices.SpatialPoint → KWA3OutputL2.OutputValue)
    (R0 C2 : ℝ) (hC2 : 0 ≤ C2) (h : EndHyp d H2 R0 C2) : S8Concl d R0 (2 * C2) := by
  intro R hR v hv hm hsupp
  obtain ⟨hm2, hmodel, hAE⟩ := h R hR v hv hm hsupp
  exact absorb hC2 hmodel (norm_le_add_sub _ _) hAE

/-- **S8 from the named end-estimate** (guards passed through). -/
theorem S8_of_EndEst
    (hE : ∀ d : KWTargetApproximation.Data, KWTargetApproximation.ValidData d →
      KWMinimumTarget.ScalarData d → EndEst d) : S8 := by
  intro d hd hs
  obtain ⟨R0, C2, H2, hC2, h⟩ := hE d hd hs
  exact ⟨R0, 2 * C2, S8Concl_of_EndHyp d H2 R0 C2 hC2 h⟩

/-- **Converse (proved).** Any S8 body gives `EndEst` with `H2 := Hpt d`: the named Prop is not stronger. -/
theorem EndEst_of_S8Concl (d : KWTargetApproximation.Data) (R0 CE : ℝ) (h : S8Concl d R0 CE) :
    EndEst d := by
  refine ⟨R0, max CE 0, KWE3HExt146.Hpt d, le_max_right _ _, ?_⟩
  intro R hR v hv hm hsupp
  refine ⟨hm, ?_, ?_⟩
  · exact (h R hR v hv hm hsupp).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [sub_self, norm_zero, mul_zero]
    exact div_nonneg (norm_nonneg _) (by norm_num)

theorem EndEst_iff (d : KWTargetApproximation.Data) : EndEst d ↔ ∃ R0 : ℝ, S8At d R0 := by
  constructor
  · rintro ⟨R0, C2, H2, hC2, h⟩
    exact ⟨R0, 2 * C2, S8Concl_of_EndHyp d H2 R0 C2 hC2 h⟩
  · rintro ⟨R0, CE, h⟩
    exact EndEst_of_S8Concl d R0 CE h

/-! ## R_0 export for the S12 seam (239 D3) -/

/-- S8 at `R0` persists at every larger radius (with the same `C_E`). -/
theorem S8Concl_mono (d : KWTargetApproximation.Data) {R0 R1 CE : ℝ} (h : S8Concl d R0 CE) (h01 : R0 ≤ R1) :
    S8Concl d R1 CE :=
  fun R hR => h R (h01.trans hR)

/-- Non-negative constant can always be taken. -/
theorem S8Concl_nonneg (d : KWTargetApproximation.Data) {R0 CE : ℝ} (h : S8Concl d R0 CE) :
    S8Concl d R0 (max CE 0) :=
  fun R hR v hv hm hs => (h R hR v hv hm hs).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- **Seam export.** From S8, for every `a`, the radius `R = max(R_0, 2a)` of the S12 seam cell carries S8 with a
non-negative `C_E`, and `R_0` itself can be taken non-negative. -/
theorem S8_export (hS8 : S8) (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (a : ℝ) :
    ∃ R0 : ℝ, 0 ≤ R0 ∧ ∃ CE : ℝ, 0 ≤ CE ∧ S8Concl d R0 CE ∧ S8Concl d (max R0 (2 * a)) CE := by
  obtain ⟨R0, CE, h⟩ := hS8 d hd hs
  have h' := S8Concl_nonneg d (S8Concl_mono d h (le_max_left R0 0))
  exact ⟨max R0 0, le_max_right _ _, max CE 0, le_max_right _ _, h',
    S8Concl_mono d h' (le_max_left _ _)⟩

/-- **Seam-facing check.** On far fields, S8 gives the `StepC3` inequality shape (Split228.lean:26-31) with
`K := C_E` (the `restrictKE` term is only added). -/
theorem stepC3_far_of_S8Concl (d : KWTargetApproximation.Data) {R0 CE : ℝ} (hCE : 0 ≤ CE)
    (h : S8Concl d R0 CE) (R : ℝ) (hR0 : R0 ≤ R) (hR : 0 ≤ R)
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hm : MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure)
    (hsupp : tsupport (KWA3SliceCore.sliceValue v) ⊆ farSet R) :
    ‖KWE3JetCarrier121.coreElement v hv‖ ≤
      CE * (‖hm.toLp (KWE3HExt146.Hpt d v)‖ +
        ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖) :=
  (h R hR0 v hv hm hsupp).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hCE)

end KWEnergyStepC3S8Lean297

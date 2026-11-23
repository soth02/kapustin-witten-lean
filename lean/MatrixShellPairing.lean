import ShellPairingInterface

/-! # Packet 019 helper A: matrix generator pairing of two core shells on the full volume

Sign bookkeeping (PI-018), tracked separately:
* **minus two** (form-slot transpose, `Cmat_transpose` + `formAct_negMatrix`) is consumed in
  `inner_LM_left`: `⟪LM F q, G q⟫ = -Σ_s Σ_f gen (a s f) F_s q * G_{(f, s.2.2)} q`.
* **minus one** (scalar IBP, `gen_pairing`) is consumed termwise in `matrix_coreShell_pairing`.
The two cancel: the volume pairing of `LM` carries a **plus** sign. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWShellAngularPairing

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- Real inner product on the fibre is the slot sum of products. -/
private theorem inner_slot_sum (y z : ValueVec) : ⟪y, z⟫_ℝ = ∑ t : Slot, y t * z t := by
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The scalar generator of a smooth function is continuous. -/
private theorem continuous_gen (a : Fin 3 → Fin 3 → ℝ) {F : SpatialPoint → ℝ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) : Continuous (gen a F) := by
  show Continuous fun z => ∑ j : Fin 3, linCoef a j z * spatialCoordDeriv F z j
  exact continuous_finset_sum _ fun j _ =>
    (linCoef_contDiff a j).continuous.mul (continuous_spatialCoordDeriv hF j)

/-- **Minus two** (form-slot transpose): the left pairing with `LM` expands through the scalar
generator acting on the *first* field's slots. -/
private theorem inner_LM_left (F G : SpatialPoint → ValueVec) (q : SpatialPoint) :
    ⟪LM F q, G q⟫_ℝ = -∑ t : Slot, ∑ f : FormSlot,
      gen (fun k j => Mmat k j (formIdx (t.1, t.2.1)) (formIdx f)) (fun z => F z t) q
        * G q (f.1, f.2, t.2.2) := by
  have hT : ∀ j : Fin 3, ⟪formAct (Cmat j q) (fieldDeriv F q j), G q⟫_ℝ
      = -⟪fieldDeriv F q j, formAct (Cmat j q) (G q)⟫_ℝ := by
    intro j
    rw [inner_formAct]
    have h : (fun a b => Cmat j q b a) = fun a b => -(Cmat j q a b) := by
      funext a b; exact Cmat_transpose j q a b
    rw [h, formAct_negMatrix, inner_neg_right]
  unfold LM
  rw [sum_inner]
  simp only [hT, Finset.sum_neg_distrib]
  congr 1
  simp only [inner_slot_sum, formAct_apply, fieldDeriv_apply, gen, linCoef, Cmat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The right pairing with `LM` through the scalar generator on the *second* field's slots. -/
private theorem inner_LM_right (F G : SpatialPoint → ValueVec) (q : SpatialPoint) :
    ⟪F q, LM G q⟫_ℝ = ∑ t : Slot, ∑ f : FormSlot,
      F q t * gen (fun k j => Mmat k j (formIdx (t.1, t.2.1)) (formIdx f))
        (fun z => G z (f.1, f.2, t.2.2)) q := by
  rw [inner_slot_sum]
  simp only [LM_apply_gen, Finset.mul_sum]

private theorem integrable_term_left {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (t : Slot) (f : FormSlot) :
    Integrable (fun q => gen (fun k j => Mmat k j (formIdx (t.1, t.2.1)) (formIdx f))
      (fun z => coreShell v r t z) q * coreShell w s (f.1, f.2, t.2.2) q)
      (volume : Measure SpatialPoint) :=
  ((continuous_gen _ (coreShell_contDiff hv hr t)).mul
    (coreShell_contDiff hw hs _).continuous).integrable_of_hasCompactSupport
    (coreShell_hasCompactSupport s _).mul_left

private theorem integrable_term_left_neg {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (t : Slot) (f : FormSlot) :
    Integrable (fun q => -(gen (fun k j => Mmat k j (formIdx (t.1, t.2.1)) (formIdx f))
      (fun z => coreShell v r t z) q * coreShell w s (f.1, f.2, t.2.2) q))
      (volume : Measure SpatialPoint) :=
  (integrable_term_left hv hw hr hs t f).neg

private theorem integrable_term_right {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (t : Slot) (f : FormSlot) :
    Integrable (fun q => coreShell v r t q * gen (fun k j => Mmat k j (formIdx (t.1, t.2.1)) (formIdx f))
      (fun z => coreShell w s (f.1, f.2, t.2.2) z) q)
      (volume : Measure SpatialPoint) :=
  ((coreShell_contDiff hv hr t).continuous.mul
    (continuous_gen _ (coreShell_contDiff hw hs _))).integrable_of_hasCompactSupport
    (coreShell_hasCompactSupport r t).mul_right

private theorem left_eq {v w : SliceCorrection} (r s : ℝ) :
    (fun q => ⟪LM (shellField v r) q, shellField w s q⟫_ℝ)
      = fun q => ∑ t : Slot, ∑ f : FormSlot,
        -(gen (fun k j => Mmat k j (formIdx (t.1, t.2.1)) (formIdx f))
          (fun z => coreShell v r t z) q * coreShell w s (f.1, f.2, t.2.2) q) := by
  funext q
  rw [inner_LM_left]
  simp only [shellField_apply, Finset.sum_neg_distrib]

private theorem right_eq {v w : SliceCorrection} (r s : ℝ) :
    (fun q => ⟪shellField v r q, LM (shellField w s) q⟫_ℝ)
      = fun q => ∑ t : Slot, ∑ f : FormSlot,
        coreShell v r t q * gen (fun k j => Mmat k j (formIdx (t.1, t.2.1)) (formIdx f))
          (fun z => coreShell w s (f.1, f.2, t.2.2) z) q := by
  funext q
  rw [inner_LM_right]
  simp only [shellField_apply]

theorem integrable_inner_LM_shell {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun q => ⟪LM (shellField v r) q, shellField w s q⟫_ℝ) (volume : Measure SpatialPoint) := by
  rw [left_eq]
  exact integrable_finset_sum _ fun t _ => integrable_finset_sum _ fun f _ =>
    (integrable_term_left hv hw hr hs t f).neg

theorem integrable_inner_shell_LM {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun q => ⟪shellField v r q, LM (shellField w s) q⟫_ℝ) (volume : Measure SpatialPoint) := by
  rw [right_eq]
  exact integrable_finset_sum _ fun t _ => integrable_finset_sum _ fun f _ =>
    integrable_term_right hv hw hr hs t f

/-- **Plus sign**: minus two (`inner_LM_left`) times minus one (`gen_pairing`, termwise). -/
theorem matrix_coreShell_pairing {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∫ q, ⟪LM (shellField v r) q, shellField w s q⟫_ℝ ∂(volume : Measure SpatialPoint)
      = ∫ q, ⟪shellField v r q, LM (shellField w s) q⟫_ℝ ∂(volume : Measure SpatialPoint) := by
  -- minus one: the scalar IBP, termwise
  have key : ∀ (t : Slot) (f : FormSlot),
      ∫ q, -(gen (fun k j => Mmat k j (formIdx (t.1, t.2.1)) (formIdx f))
          (fun z => coreShell v r t z) q * coreShell w s (f.1, f.2, t.2.2) q)
          ∂(volume : Measure SpatialPoint)
        = ∫ q, coreShell v r t q * gen (fun k j => Mmat k j (formIdx (t.1, t.2.1)) (formIdx f))
          (fun z => coreShell w s (f.1, f.2, t.2.2) z) q ∂(volume : Measure SpatialPoint) := by
    intro t f
    rw [integral_neg]
    exact (congrArg Neg.neg (gen_pairing (Mmat_entry_antisym _ _) (coreShell_contDiff hv hr t)
      (coreShell_hasCompactSupport r t) (coreShell_contDiff hw hs _)
      (coreShell_hasCompactSupport s _))).trans (neg_neg _)
  rw [left_eq, right_eq,
    integral_finset_sum _ (fun t _ => integrable_finset_sum _ fun f _ =>
      integrable_term_left_neg hv hw hr hs t f),
    integral_finset_sum _ (fun t _ => integrable_finset_sum _ fun f _ =>
      integrable_term_right hv hw hr hs t f)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finset_sum _ (fun f _ => integrable_term_left_neg hv hw hr hs t f),
    integral_finset_sum _ (fun f _ => integrable_term_right hv hw hr hs t f)]
  exact Finset.sum_congr rfl fun f _ => key t f

end KWShellAngularPairing

end

#print axioms KWShellAngularPairing.matrix_coreShell_pairing
#print axioms KWShellAngularPairing.integrable_inner_LM_shell
#print axioms KWShellAngularPairing.integrable_inner_shell_LM

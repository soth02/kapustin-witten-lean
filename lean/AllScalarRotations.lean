import ScalarIBP032Interface

/-! # Packet 032, lane A — the scalar rotation skew-pairing for **all** index pairs

Extends the accepted review-030 `KWScalarIBP.rotation_skew_pairing` (the `(0,1)` instance) to every
`k j : Fin 3`, for arbitrary `SliceCore` fields, arbitrary slots and independent positive radii,
on the actual hemisphere measure `σplus`.

Three literal finite collapses of `Γ(u)T` on `slotEmbed`-ed single-slot fields are used:

| pair | source form index `p` | output form index `q` | collapse |
|------|-----------------------|-----------------------|----------|
| `(0,1)` | `1` = `(0,1)` | `2` = `(0,2)` | accepted review-030 |
| `(0,2)` | `0` = `(0,0)` | `6` = `(1,2)` | `gammaT_slotEmbed_apply_02` |
| `(1,2)` | `1` = `(0,1)` | `4` = `(1,0)` | `gammaT_slotEmbed_apply_12` |

Both new rows are verified **inside Lean** by the same `simp only` expansion of the literal
`formAct` / `K` / `K1` / `K2` / `K3` tables that the accepted `(0,1)` row uses; each gives `+rot k j`
in the source→output direction and `-rot k j` in the mirrored direction, i.e. exactly the accepted
orientation.  The reverse pairs come from `rot_antisymm`, the diagonal from `rot_self`.

Integrability of each product is obtained **separately** from the accepted review-020 declarations
`integrable_core_gamma_tangential_left` / `..._right` composed through the `slotEmbed` collapse,
never from an integrable sum or difference.

No integration by parts is performed here and no new axiom is introduced. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace KWScalarIBP032A

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The two new single-slot index choices -/

/-- Form slot `0` (`a`-field, component `0`) with Lie index `l` — source for `L₀₂`. -/
noncomputable def slotP02 (l : Fin 3) : Slot := ((0 : Fin 2), (0 : Fin 4), l)
/-- Form slot `6` (`b`-field, component `2`) with Lie index `l` — output for `L₀₂`. -/
noncomputable def slotQ02 (l : Fin 3) : Slot := ((1 : Fin 2), (2 : Fin 4), l)
/-- Form slot `1` (`a`-field, component `1`) with Lie index `l` — source for `L₁₂`. -/
noncomputable def slotP12 (l : Fin 3) : Slot := ((0 : Fin 2), (1 : Fin 4), l)
/-- Form slot `4` (`b`-field, component `0`) with Lie index `l` — output for `L₁₂`. -/
noncomputable def slotQ12 (l : Fin 3) : Slot := ((1 : Fin 2), (0 : Fin 4), l)

/-! ## 2. The literal finite collapses -/

/-- `(p,q) = (0,6)` collapses to `+rot 0 2`. -/
theorem gammaT_slotEmbed_apply_02 (v : SliceCorrection) (a : Slot) (l : Fin 3) (r : ℝ)
    (u : sphere (0 : E3) 1) :
    gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed a (slotP02 l) v) r u)) (slotQ02 l)
      = rot 0 2 (slotFun v a) u r := by
  rw [gammaFiber_apply]
  simp only [formAct_apply, slotP02, slotQ02, tangentialTerm_slotEmbed, if_pos rfl]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_three,
    formIdx_00, formIdx_01, formIdx_02, formIdx_03, formIdx_10, formIdx_11, formIdx_12, formIdx_13,
    K, K1, K2, K3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons,
    zero_mul, one_mul, neg_mul, mul_zero, mul_one, mul_neg, add_zero, zero_add, neg_zero]
  simp only [if_true, rot]
  ring

/-- `(p,q) = (6,0)` (mirrored) collapses to `-rot 0 2`. -/
theorem gammaT_slotEmbed_apply_02' (w : SliceCorrection) (b : Slot) (l : Fin 3) (s : ℝ)
    (u : sphere (0 : E3) 1) :
    gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed b (slotQ02 l) w) s u)) (slotP02 l)
      = -rot 0 2 (slotFun w b) u s := by
  rw [gammaFiber_apply]
  simp only [formAct_apply, slotP02, slotQ02, tangentialTerm_slotEmbed, if_pos rfl]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_three,
    formIdx_00, formIdx_01, formIdx_02, formIdx_03, formIdx_10, formIdx_11, formIdx_12, formIdx_13,
    K, K1, K2, K3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons,
    zero_mul, one_mul, neg_mul, mul_zero, mul_one, mul_neg, add_zero, zero_add, neg_zero]
  simp only [if_true, rot]
  ring

/-- `(p,q) = (1,4)` collapses to `+rot 1 2`. -/
theorem gammaT_slotEmbed_apply_12 (v : SliceCorrection) (a : Slot) (l : Fin 3) (r : ℝ)
    (u : sphere (0 : E3) 1) :
    gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed a (slotP12 l) v) r u)) (slotQ12 l)
      = rot 1 2 (slotFun v a) u r := by
  rw [gammaFiber_apply]
  simp only [formAct_apply, slotP12, slotQ12, tangentialTerm_slotEmbed, if_pos rfl]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_three,
    formIdx_00, formIdx_01, formIdx_02, formIdx_03, formIdx_10, formIdx_11, formIdx_12, formIdx_13,
    K, K1, K2, K3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons,
    zero_mul, one_mul, neg_mul, mul_zero, mul_one, mul_neg, add_zero, zero_add, neg_zero]
  simp only [if_true, rot]
  ring

/-- `(p,q) = (4,1)` (mirrored) collapses to `-rot 1 2`. -/
theorem gammaT_slotEmbed_apply_12' (w : SliceCorrection) (b : Slot) (l : Fin 3) (s : ℝ)
    (u : sphere (0 : E3) 1) :
    gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed b (slotQ12 l) w) s u)) (slotP12 l)
      = -rot 1 2 (slotFun w b) u s := by
  rw [gammaFiber_apply]
  simp only [formAct_apply, slotP12, slotQ12, tangentialTerm_slotEmbed, if_pos rfl]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_three,
    formIdx_00, formIdx_01, formIdx_02, formIdx_03, formIdx_10, formIdx_11, formIdx_12, formIdx_13,
    K, K1, K2, K3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons,
    zero_mul, one_mul, neg_mul, mul_zero, mul_one, mul_neg, add_zero, zero_add, neg_zero]
  simp only [if_true, rot]
  ring

/-! ## 3. Generic transfer from a collapse pair to pairing + separate integrability -/

/-- From a source/output collapse pair for the index pair `(k, j)`, the skew pairing **and** the two
product integrability statements, each obtained separately from the accepted review-020 left/right
integrability declarations. -/
theorem pairing_of_collapse (P Q : Fin 3 → Slot) (k j : Fin 3)
    (hcP : ∀ (v : SliceCorrection) (a : Slot) (l : Fin 3) (r : ℝ) (u : sphere (0 : E3) 1),
      gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed a (P l) v) r u)) (Q l)
        = rot k j (slotFun v a) u r)
    (hcQ : ∀ (w : SliceCorrection) (b : Slot) (l : Fin 3) (s : ℝ) (u : sphere (0 : E3) 1),
      gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed b (Q l) w) s u)) (P l)
        = -rot k j (slotFun w b) u s)
    {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) (a b : Slot) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    ((∫ u, rot k j (slotFun v a) u r * slotFun w b (polarR s u) ∂σplus)
        = -∫ u, slotFun v a (polarR r u) * rot k j (slotFun w b) u s ∂σplus)
      ∧ Integrable (fun u => rot k j (slotFun v a) u r * slotFun w b (polarR s u)) σplus
      ∧ Integrable (fun u => slotFun v a (polarR r u) * rot k j (slotFun w b) u s) σplus := by
  have hV : SliceCore (slotEmbed a (P 0) v) := slotEmbed_core hv a (P 0)
  have hW : SliceCore (slotEmbed b (Q 0) w) := slotEmbed_core hw b (Q 0)
  have hL : ∀ u : sphere (0 : E3) 1,
      ⟪gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed a (P 0) v) r u)),
        valueOutput (slotEmbed b (Q 0) w) s u⟫_ℝ
        = rot k j (slotFun v a) u r * slotFun w b (polarR s u) := by
    intro u
    rw [inner_slot_sum', Finset.sum_eq_single (Q 0)]
    · rw [valueOutput_slotEmbed, if_pos rfl, hcP]
    · intro t _ ht; rw [valueOutput_slotEmbed, if_neg ht, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hR : ∀ u : sphere (0 : E3) 1,
      ⟪valueOutput (slotEmbed a (P 0) v) r u,
        gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed b (Q 0) w) s u))⟫_ℝ
        = -(slotFun v a (polarR r u) * rot k j (slotFun w b) u s) := by
    intro u
    rw [inner_slot_sum', Finset.sum_eq_single (P 0)]
    · rw [valueOutput_slotEmbed, if_pos rfl, hcQ]
      ring
    · intro t _ ht; rw [valueOutput_slotEmbed, if_neg ht, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ⟨?_, ?_, ?_⟩
  · have hpair := core_gamma_tangential_pairing hV hW hr hs
    rw [integral_congr_ae (Filter.Eventually.of_forall hL)] at hpair
    rw [integral_congr_ae (Filter.Eventually.of_forall hR)] at hpair
    rw [hpair, integral_neg]
  · exact (integrable_core_gamma_tangential_left hV hW r s).congr
      (Filter.Eventually.of_forall hL)
  · have hneg := (integrable_core_gamma_tangential_right hV hW r s).congr
      (Filter.Eventually.of_forall hR)
    exact hneg.neg.congr (Filter.Eventually.of_forall (fun u => neg_neg _))

/-- The two product integrability statements alone, obtained **separately** from the accepted
review-020 left/right declarations composed through the `slotEmbed` collapse.  No positivity of the
radii and no integration-by-parts identity is used, and neither statement is inferred from an
integrable sum or difference. -/
theorem integ_of_collapse (P Q : Fin 3 → Slot) (k j : Fin 3)
    (hcP : ∀ (v : SliceCorrection) (a : Slot) (l : Fin 3) (r : ℝ) (u : sphere (0 : E3) 1),
      gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed a (P l) v) r u)) (Q l)
        = rot k j (slotFun v a) u r)
    (hcQ : ∀ (w : SliceCorrection) (b : Slot) (l : Fin 3) (s : ℝ) (u : sphere (0 : E3) 1),
      gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed b (Q l) w) s u)) (P l)
        = -rot k j (slotFun w b) u s)
    {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) (a b : Slot) (r s : ℝ) :
    Integrable (fun u => rot k j (slotFun v a) u r * slotFun w b (polarR s u)) σplus
      ∧ Integrable (fun u => slotFun v a (polarR r u) * rot k j (slotFun w b) u s) σplus := by
  have hV : SliceCore (slotEmbed a (P 0) v) := slotEmbed_core hv a (P 0)
  have hW : SliceCore (slotEmbed b (Q 0) w) := slotEmbed_core hw b (Q 0)
  have hL : ∀ u : sphere (0 : E3) 1,
      ⟪gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed a (P 0) v) r u)),
        valueOutput (slotEmbed b (Q 0) w) s u⟫_ℝ
        = rot k j (slotFun v a) u r * slotFun w b (polarR s u) := by
    intro u
    rw [inner_slot_sum', Finset.sum_eq_single (Q 0)]
    · rw [valueOutput_slotEmbed, if_pos rfl, hcP]
    · intro t _ ht; rw [valueOutput_slotEmbed, if_neg ht, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hR : ∀ u : sphere (0 : E3) 1,
      ⟪valueOutput (slotEmbed a (P 0) v) r u,
        gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed b (Q 0) w) s u))⟫_ℝ
        = -(slotFun v a (polarR r u) * rot k j (slotFun w b) u s) := by
    intro u
    rw [inner_slot_sum', Finset.sum_eq_single (P 0)]
    · rw [valueOutput_slotEmbed, if_pos rfl, hcQ]
      ring
    · intro t _ ht; rw [valueOutput_slotEmbed, if_neg ht, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ⟨?_, ?_⟩
  · exact (integrable_core_gamma_tangential_left hV hW r s).congr
      (Filter.Eventually.of_forall hL)
  · have hneg := (integrable_core_gamma_tangential_right hV hW r s).congr
      (Filter.Eventually.of_forall hR)
    exact hneg.neg.congr (Filter.Eventually.of_forall (fun u => neg_neg _))

/-! ## 4. The three canonical pairs -/

/-- Pairing + separate integrability for `(k, j) = (0, 1)`, from the accepted review-030 collapse. -/
theorem base_01 {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) (a b : Slot)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ((∫ u, rot 0 1 (slotFun v a) u r * slotFun w b (polarR s u) ∂σplus)
        = -∫ u, slotFun v a (polarR r u) * rot 0 1 (slotFun w b) u s ∂σplus)
      ∧ Integrable (fun u => rot 0 1 (slotFun v a) u r * slotFun w b (polarR s u)) σplus
      ∧ Integrable (fun u => slotFun v a (polarR r u) * rot 0 1 (slotFun w b) u s) σplus :=
  pairing_of_collapse slotP slotQ 0 1
    (fun v a l r u => by rw [rot_zero_one]; exact gammaT_slotEmbed_apply v a l r u)
    (fun w b l s u => by rw [rot_zero_one]; exact gammaT_slotEmbed_apply' w b l s u)
    hv hw a b hr hs

/-- Pairing + separate integrability for `(k, j) = (0, 2)`. -/
theorem base_02 {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) (a b : Slot)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ((∫ u, rot 0 2 (slotFun v a) u r * slotFun w b (polarR s u) ∂σplus)
        = -∫ u, slotFun v a (polarR r u) * rot 0 2 (slotFun w b) u s ∂σplus)
      ∧ Integrable (fun u => rot 0 2 (slotFun v a) u r * slotFun w b (polarR s u)) σplus
      ∧ Integrable (fun u => slotFun v a (polarR r u) * rot 0 2 (slotFun w b) u s) σplus :=
  pairing_of_collapse slotP02 slotQ02 0 2 gammaT_slotEmbed_apply_02 gammaT_slotEmbed_apply_02'
    hv hw a b hr hs

/-- Pairing + separate integrability for `(k, j) = (1, 2)`. -/
theorem base_12 {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) (a b : Slot)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ((∫ u, rot 1 2 (slotFun v a) u r * slotFun w b (polarR s u) ∂σplus)
        = -∫ u, slotFun v a (polarR r u) * rot 1 2 (slotFun w b) u s ∂σplus)
      ∧ Integrable (fun u => rot 1 2 (slotFun v a) u r * slotFun w b (polarR s u)) σplus
      ∧ Integrable (fun u => slotFun v a (polarR r u) * rot 1 2 (slotFun w b) u s) σplus :=
  pairing_of_collapse slotP12 slotQ12 1 2 gammaT_slotEmbed_apply_12 gammaT_slotEmbed_apply_12'
    hv hw a b hr hs

/-! ## 5. Index swap and the diagonal -/

/-- Swapping the index pair preserves the whole package, by `rot_antisymm`. -/
theorem swap_package {v w : SliceCorrection} (a b : Slot) (k j : Fin 3) {r s : ℝ}
    (h : ((∫ u, rot k j (slotFun v a) u r * slotFun w b (polarR s u) ∂σplus)
          = -∫ u, slotFun v a (polarR r u) * rot k j (slotFun w b) u s ∂σplus)
        ∧ Integrable (fun u => rot k j (slotFun v a) u r * slotFun w b (polarR s u)) σplus
        ∧ Integrable (fun u => slotFun v a (polarR r u) * rot k j (slotFun w b) u s) σplus) :
    ((∫ u, rot j k (slotFun v a) u r * slotFun w b (polarR s u) ∂σplus)
        = -∫ u, slotFun v a (polarR r u) * rot j k (slotFun w b) u s ∂σplus)
      ∧ Integrable (fun u => rot j k (slotFun v a) u r * slotFun w b (polarR s u)) σplus
      ∧ Integrable (fun u => slotFun v a (polarR r u) * rot j k (slotFun w b) u s) σplus := by
  obtain ⟨hp, hil, hir⟩ := h
  have e1 : ∀ u : sphere (0 : E3) 1,
      rot j k (slotFun v a) u r * slotFun w b (polarR s u)
        = -(rot k j (slotFun v a) u r * slotFun w b (polarR s u)) := by
    intro u; rw [rot_antisymm j k]; ring
  have e2 : ∀ u : sphere (0 : E3) 1,
      slotFun v a (polarR r u) * rot j k (slotFun w b) u s
        = -(slotFun v a (polarR r u) * rot k j (slotFun w b) u s) := by
    intro u; rw [rot_antisymm j k]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_congr_ae (Filter.Eventually.of_forall e1),
      integral_congr_ae (Filter.Eventually.of_forall e2), integral_neg, integral_neg, hp, neg_neg]
  · exact hil.neg.congr (Filter.Eventually.of_forall (fun u => (e1 u).symm))
  · exact hir.neg.congr (Filter.Eventually.of_forall (fun u => (e2 u).symm))

/-- The diagonal package, from `rot_self`. -/
theorem diag_package {v w : SliceCorrection} (a b : Slot) (j : Fin 3) {r s : ℝ} :
    ((∫ u, rot j j (slotFun v a) u r * slotFun w b (polarR s u) ∂σplus)
        = -∫ u, slotFun v a (polarR r u) * rot j j (slotFun w b) u s ∂σplus)
      ∧ Integrable (fun u => rot j j (slotFun v a) u r * slotFun w b (polarR s u)) σplus
      ∧ Integrable (fun u => slotFun v a (polarR r u) * rot j j (slotFun w b) u s) σplus := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rot_self]

/-! ## 6. The full package for every index pair -/

/-- **All nine index pairs**: the skew pairing together with the two product integrability
statements, for arbitrary core fields, arbitrary slots and independent positive radii. -/
theorem rotation_package_all {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (a b : Slot) (k j : Fin 3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ((∫ u, rot k j (slotFun v a) u r * slotFun w b (polarR s u) ∂σplus)
        = -∫ u, slotFun v a (polarR r u) * rot k j (slotFun w b) u s ∂σplus)
      ∧ Integrable (fun u => rot k j (slotFun v a) u r * slotFun w b (polarR s u)) σplus
      ∧ Integrable (fun u => slotFun v a (polarR r u) * rot k j (slotFun w b) u s) σplus := by
  have htri : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases htri k with hk | hk | hk <;> rcases htri j with hj | hj | hj <;> subst hk <;> subst hj
  · exact diag_package a b 0
  · exact base_01 hv hw a b hr hs
  · exact base_02 hv hw a b hr hs
  · exact swap_package a b 0 1 (base_01 hv hw a b hr hs)
  · exact diag_package a b 1
  · exact base_12 hv hw a b hr hs
  · exact swap_package a b 0 2 (base_02 hv hw a b hr hs)
  · exact swap_package a b 1 2 (base_12 hv hw a b hr hs)
  · exact diag_package a b 2

/-- **The scalar rotation skew-pairing for every index pair.** -/
theorem rotation_skew_pairing_all {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (a b : Slot) (k j : Fin 3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ u, rot k j (slotFun v a) u r * slotFun w b (polarR s u) ∂σplus)
      = -∫ u, slotFun v a (polarR r u) * rot k j (slotFun w b) u s ∂σplus :=
  (rotation_package_all hv hw a b k j hr hs).1

/-- **All nine index pairs, integrability only**: no positivity of the radii, and each statement
comes separately from the accepted review-020 declarations through the `slotEmbed` collapse. -/
theorem integrable_package_all {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (a b : Slot) (k j : Fin 3) (r s : ℝ) :
    Integrable (fun u => rot k j (slotFun v a) u r * slotFun w b (polarR s u)) σplus
      ∧ Integrable (fun u => slotFun v a (polarR r u) * rot k j (slotFun w b) u s) σplus := by
  have i01 : ∀ (r s : ℝ),
      Integrable (fun u => rot 0 1 (slotFun v a) u r * slotFun w b (polarR s u)) σplus
        ∧ Integrable (fun u => slotFun v a (polarR r u) * rot 0 1 (slotFun w b) u s) σplus :=
    fun r s => integ_of_collapse slotP slotQ 0 1
      (fun v a l r u => by rw [rot_zero_one]; exact gammaT_slotEmbed_apply v a l r u)
      (fun w b l s u => by rw [rot_zero_one]; exact gammaT_slotEmbed_apply' w b l s u)
      hv hw a b r s
  have i02 : ∀ (r s : ℝ),
      Integrable (fun u => rot 0 2 (slotFun v a) u r * slotFun w b (polarR s u)) σplus
        ∧ Integrable (fun u => slotFun v a (polarR r u) * rot 0 2 (slotFun w b) u s) σplus :=
    fun r s => integ_of_collapse slotP02 slotQ02 0 2 gammaT_slotEmbed_apply_02
      gammaT_slotEmbed_apply_02' hv hw a b r s
  have i12 : ∀ (r s : ℝ),
      Integrable (fun u => rot 1 2 (slotFun v a) u r * slotFun w b (polarR s u)) σplus
        ∧ Integrable (fun u => slotFun v a (polarR r u) * rot 1 2 (slotFun w b) u s) σplus :=
    fun r s => integ_of_collapse slotP12 slotQ12 1 2 gammaT_slotEmbed_apply_12
      gammaT_slotEmbed_apply_12' hv hw a b r s
  have hsw : ∀ (k j : Fin 3),
      (Integrable (fun u => rot k j (slotFun v a) u r * slotFun w b (polarR s u)) σplus
        ∧ Integrable (fun u => slotFun v a (polarR r u) * rot k j (slotFun w b) u s) σplus) →
      (Integrable (fun u => rot j k (slotFun v a) u r * slotFun w b (polarR s u)) σplus
        ∧ Integrable (fun u => slotFun v a (polarR r u) * rot j k (slotFun w b) u s) σplus) := by
    intro k j h
    obtain ⟨hil, hir⟩ := h
    have e1 : ∀ u : sphere (0 : E3) 1,
        -(rot k j (slotFun v a) u r * slotFun w b (polarR s u))
          = rot j k (slotFun v a) u r * slotFun w b (polarR s u) := by
      intro u; rw [rot_antisymm j k]; ring
    have e2 : ∀ u : sphere (0 : E3) 1,
        -(slotFun v a (polarR r u) * rot k j (slotFun w b) u s)
          = slotFun v a (polarR r u) * rot j k (slotFun w b) u s := by
      intro u; rw [rot_antisymm j k]; ring
    exact ⟨hil.neg.congr (Filter.Eventually.of_forall e1),
      hir.neg.congr (Filter.Eventually.of_forall e2)⟩
  have hdiag : ∀ j : Fin 3,
      Integrable (fun u => rot j j (slotFun v a) u r * slotFun w b (polarR s u)) σplus
        ∧ Integrable (fun u => slotFun v a (polarR r u) * rot j j (slotFun w b) u s) σplus := by
    intro j; constructor <;> simp [rot_self]
  have htri : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases htri k with hk | hk | hk <;> rcases htri j with hj | hj | hj <;> subst hk <;> subst hj
  · exact hdiag 0
  · exact i01 r s
  · exact i02 r s
  · exact hsw 0 1 (i01 r s)
  · exact hdiag 1
  · exact i12 r s
  · exact hsw 0 2 (i02 r s)
  · exact hsw 1 2 (i12 r s)
  · exact hdiag 2

/-- Integrability of the left product, for every index pair. -/
theorem integrable_rot_mul_left {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (a b : Slot) (k j : Fin 3) (r s : ℝ) :
    Integrable (fun u => rot k j (slotFun v a) u r * slotFun w b (polarR s u)) σplus :=
  (integrable_package_all hv hw a b k j r s).1

/-- Integrability of the right product, for every index pair. -/
theorem integrable_mul_rot_right {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (a b : Slot) (k j : Fin 3) (r s : ℝ) :
    Integrable (fun u => slotFun v a (polarR r u) * rot k j (slotFun w b) u s) σplus :=
  (integrable_package_all hv hw a b k j r s).2

end KWScalarIBP032A

end

#print axioms KWScalarIBP032A.gammaT_slotEmbed_apply_02
#print axioms KWScalarIBP032A.gammaT_slotEmbed_apply_12
#print axioms KWScalarIBP032A.rotation_skew_pairing_all
#print axioms KWScalarIBP032A.integrable_package_all
#print axioms KWScalarIBP032A.integrable_rot_mul_left
#print axioms KWScalarIBP032A.integrable_mul_rot_right

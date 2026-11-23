import ScalarIBPInterface

/-! # Packet 029 — the scalar rotation skew-pairing on the actual hemisphere

From the accepted review-020 `core_gamma_tangential_pairing` (independent core fields, independent
positive radii, actual `σplus`, 24-slot Euclidean fibre, plus sign) this module extracts the
**scalar** identity

    ∫ (L₀₁ F) G dσplus = - ∫ F (L₀₁ G) dσplus,    L₀₁ H = u₀ D₁ H - u₁ D₀ H,

where `F = slotFun v a`, `G = slotFun w b` are actual slot scalars of core corrections and `D_j` is
the accepted `angularDeriv` (the factor `r` is already inside it).  The extraction is the literal
finite evaluation of `Γ(u)T` on `slotEmbed`-ed single-slot fields at the form indices `1` and `2`:
`(K_k K_j)[2][1]` is nonzero only for `(k,j) ∈ {(0,1),(1,0)}`, with values `+1, -1`, so the whole
fibre collapses to the single rotation.  Checked exactly in `computation/clifford_pairs.py`.

No integration by parts is performed here and no new axiom is introduced. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace KWScalarIBP

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- The `(0,1)` angular rotation of a scalar field, sampled at radius `r` and direction `u`. -/
def rot01 (F : SpatialPoint → ℝ) (u : sphere (0 : E3) 1) (r : ℝ) : ℝ :=
  (u : E3) 0 * angularDeriv F u r 1 - (u : E3) 1 * angularDeriv F u r 0

/-- Form slot `1` (`a`-field, component `1`) with Lie index `l`. -/
noncomputable def slotP (l : Fin 3) : Slot := ((0 : Fin 2), (1 : Fin 4), l)
/-- Form slot `2` (`a`-field, component `2`) with Lie index `l`. -/
noncomputable def slotQ (l : Fin 3) : Slot := ((0 : Fin 2), (2 : Fin 4), l)

/-- The `tangentialTerm` of a single-slot embedded core, evaluated at an arbitrary slot. -/
theorem tangentialTerm_slotEmbed (v : SliceCorrection) (a : Slot) (pf : Fin 2) (pc : Fin 4) (l : Fin 3) (r : ℝ)
    (u : sphere (0 : E3) 1) (t : Slot) :
    tangentialTerm (angularOutput (slotEmbed a (pf, pc, l) v) r u) t
      = if t.2.2 = l then ∑ j : Fin 3,
          K j (formIdx (t.1, t.2.1)) (formIdx (pf, pc)) * angularDeriv (slotFun v a) u r j else 0 := by
  rw [tangentialTerm, KWAngularOperator.sum_apply_slot]
  by_cases h : t.2.2 = l
  · subst h
    rw [if_pos rfl]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [formAct_apply]
    refine (Finset.sum_eq_single_of_mem ((pf, pc) : FormSlot) (Finset.mem_univ _) ?_).trans ?_
    · intro f _ hf
      rw [derivPart_slotEmbed]
      have hne : ¬ ((f.1, f.2, t.2.2) = (pf, pc, t.2.2)) := by
        simp only [Prod.ext_iff]
        rintro ⟨h1, h2, -⟩
        exact hf (Prod.ext h1 h2)
      simp [hne]
    · rw [derivPart_slotEmbed]; simp
  · rw [if_neg h, Finset.sum_eq_zero]
    intro j _
    rw [formAct_apply, Finset.sum_eq_zero]
    intro f _
    rw [derivPart_slotEmbed]
    have : ¬ ((f.1, f.2, t.2.2) = (pf, pc, l)) := by
      simp only [Prod.ext_iff]; rintro ⟨-, -, h3⟩; exact h h3
    simp [this]

/-- **The finite collapse** (`p` = form index 1, `q` = form index 2): `+rot01`. -/
theorem gammaT_slotEmbed_apply (v : SliceCorrection) (a : Slot) (l : Fin 3) (r : ℝ)
    (u : sphere (0 : E3) 1) :
    gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed a (slotP l) v) r u)) (slotQ l)
      = rot01 (slotFun v a) u r := by
  rw [gammaFiber_apply]
  simp only [formAct_apply, slotP, slotQ, tangentialTerm_slotEmbed, if_pos rfl]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_three,
    formIdx_00, formIdx_01, formIdx_02, formIdx_03, formIdx_10, formIdx_11, formIdx_12, formIdx_13,
    K, K1, K2, K3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons,
    zero_mul, one_mul, neg_mul, mul_zero, mul_one, mul_neg, add_zero, zero_add, neg_zero]
  simp [rot01]
  ring

/-- **The mirrored collapse** (`p` = form index 2, `q` = form index 1): `-rot01`. -/
theorem gammaT_slotEmbed_apply' (w : SliceCorrection) (b : Slot) (l : Fin 3) (s : ℝ)
    (u : sphere (0 : E3) 1) :
    gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed b (slotQ l) w) s u)) (slotP l)
      = -rot01 (slotFun w b) u s := by
  rw [gammaFiber_apply]
  simp only [formAct_apply, slotP, slotQ, tangentialTerm_slotEmbed, if_pos rfl]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_three,
    formIdx_00, formIdx_01, formIdx_02, formIdx_03, formIdx_10, formIdx_11, formIdx_12, formIdx_13,
    K, K1, K2, K3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons,
    zero_mul, one_mul, neg_mul, mul_zero, mul_one, mul_neg, add_zero, zero_add, neg_zero]
  simp [rot01]
  ring

/-- **Scalar rotation skew-pairing** on the actual hemisphere, for independent core fields and
independent positive radii. -/
theorem rotation_skew_pairing {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (a b : Slot) (l : Fin 3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ u, rot01 (slotFun v a) u r * slotFun w b (polarR s u) ∂σplus)
      = -∫ u, slotFun v a (polarR r u) * rot01 (slotFun w b) u s ∂σplus := by
  have hV : SliceCore (slotEmbed a (slotP l) v) := slotEmbed_core hv a (slotP l)
  have hW : SliceCore (slotEmbed b (slotQ l) w) := slotEmbed_core hw b (slotQ l)
  have hpair := core_gamma_tangential_pairing hV hW hr hs
  have hL : ∀ u : sphere (0 : E3) 1,
      ⟪gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed a (slotP l) v) r u)),
        valueOutput (slotEmbed b (slotQ l) w) s u⟫_ℝ
        = rot01 (slotFun v a) u r * slotFun w b (polarR s u) := by
    intro u
    rw [inner_slot_sum', Finset.sum_eq_single (slotQ l)]
    · rw [valueOutput_slotEmbed, if_pos rfl, gammaT_slotEmbed_apply]
    · intro t _ ht; rw [valueOutput_slotEmbed, if_neg ht, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hR : ∀ u : sphere (0 : E3) 1,
      ⟪valueOutput (slotEmbed a (slotP l) v) r u,
        gammaFiber (u : E3) (tangentialTerm (angularOutput (slotEmbed b (slotQ l) w) s u))⟫_ℝ
        = -(slotFun v a (polarR r u) * rot01 (slotFun w b) u s) := by
    intro u
    rw [inner_slot_sum', Finset.sum_eq_single (slotP l)]
    · rw [valueOutput_slotEmbed, if_pos rfl, gammaT_slotEmbed_apply']
      ring
    · intro t _ ht; rw [valueOutput_slotEmbed, if_neg ht, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [integral_congr_ae (Filter.Eventually.of_forall hL)] at hpair
  rw [integral_congr_ae (Filter.Eventually.of_forall hR)] at hpair
  rw [hpair, integral_neg]

end KWScalarIBP

end

#print axioms KWScalarIBP.gammaT_slotEmbed_apply
#print axioms KWScalarIBP.rotation_skew_pairing

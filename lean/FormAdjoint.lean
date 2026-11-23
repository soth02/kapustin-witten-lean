import CAngularOperatorInterface

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWPotentialSymmetry

open MeasureTheory Set Finset Metric
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets KWStaticKWAlgebra
open KWAngularCarrier KWValueCarrier KWAngularClosedGraph KWAngularJointAdmission KWRegularityImports
open KWAngularOperator
open scoped RealInnerProductSpace InnerProductSpace

/-! ## Form-index bookkeeping -/

theorem formIdx_injective : Function.Injective formIdx := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [formIdx, Fin.mk.injEq] at h
  have ha := a.isLt
  have ha' := a'.isLt
  have hb := b.isLt
  have hb' := b'.isLt
  simp only [Prod.mk.injEq, Fin.ext_iff]
  omega

theorem sum_formIdx (F : Fin 8 → ℝ) : ∑ f : FormSlot, F (formIdx f) = ∑ l : Fin 8, F l := by
  have hbij : Function.Bijective formIdx :=
    (Fintype.bijective_iff_injective_and_card formIdx).mpr ⟨formIdx_injective, by simp⟩
  exact Fintype.sum_bijective formIdx hbij (fun f => F (formIdx f)) F (fun _ => rfl)

/-! ## Linearity of `formAct` in the vector -/

theorem formAct_add (M : Fin 8 → Fin 8 → ℝ) (x x' : ValueVec) :
    formAct M (x + x') = formAct M x + formAct M x' := by
  ext s
  simp [formAct_apply, mul_add, Finset.sum_add_distrib]

theorem formAct_smul (M : Fin 8 → Fin 8 → ℝ) (c : ℝ) (x : ValueVec) :
    formAct M (c • x) = c • formAct M x := by
  ext s
  simp only [formAct_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

theorem formAct_neg (M : Fin 8 → Fin 8 → ℝ) (x : ValueVec) : formAct M (-x) = -formAct M x := by
  ext s
  simp [formAct_apply, Finset.sum_neg_distrib]

theorem formAct_zero (M : Fin 8 → Fin 8 → ℝ) : formAct M (0 : ValueVec) = 0 := by
  ext s
  simp [formAct_apply]

theorem formAct_sum {ι : Type} (s : Finset ι) (M : Fin 8 → Fin 8 → ℝ) (x : ι → ValueVec) :
    formAct M (∑ i ∈ s, x i) = ∑ i ∈ s, formAct M (x i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [formAct_zero]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, formAct_add, ih]

/-! ## Linearity of `formAct` in the matrix -/

theorem formAct_addMatrix (M M' : Fin 8 → Fin 8 → ℝ) (x : ValueVec) :
    formAct (fun a b => M a b + M' a b) x = formAct M x + formAct M' x := by
  ext s
  simp [formAct_apply, add_mul, Finset.sum_add_distrib]

theorem formAct_negMatrix (M : Fin 8 → Fin 8 → ℝ) (x : ValueVec) :
    formAct (fun a b => -(M a b)) x = -formAct M x := by
  ext s
  simp [formAct_apply, neg_mul, Finset.sum_neg_distrib]

theorem formAct_zeroMatrix (x : ValueVec) : formAct (fun _ _ => (0 : ℝ)) x = 0 := by
  ext s
  simp [formAct_apply]

/-! ## Composition, diagonal action, and the transpose identity -/

theorem formAct_formAct (M M' : Fin 8 → Fin 8 → ℝ) (x : ValueVec) :
    formAct M (formAct M' x) = formAct (fun a b => ∑ l : Fin 8, M a l * M' l b) x := by
  ext s
  simp only [formAct_apply]
  have h : ∀ a b : Fin 8,
      ∑ l : Fin 8, M a l * M' l b = ∑ f : FormSlot, M a (formIdx f) * M' (formIdx f) b :=
    fun a b => (sum_formIdx (fun l => M a l * M' l b)).symm
  simp only [h, Finset.sum_mul, Finset.mul_sum, Prod.mk.eta]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by ring

theorem formAct_diag (c : ℝ) (x : ValueVec) :
    formAct (fun a b => if a = b then c else 0) x = c • x := by
  ext s
  simp [formAct_apply, formIdx_injective.eq_iff, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem inner_formAct (M : Fin 8 → Fin 8 → ℝ) (x x' : ValueVec) :
    ⟪formAct M x, x'⟫_ℝ = ⟪x, formAct (fun a b => M b a) x'⟫_ℝ := by
  have hin : ∀ y z : ValueVec, ⟪y, z⟫_ℝ = ∑ s : Slot, y s * z s := fun y z => by
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have key : ∑ p : Slot × FormSlot,
        M (formIdx (p.1.1, p.1.2.1)) (formIdx p.2) * x (p.2.1, p.2.2, p.1.2.2) * x' p.1
      = ∑ p : Slot × FormSlot,
        x p.1 * (M (formIdx p.2) (formIdx (p.1.1, p.1.2.1)) * x' (p.2.1, p.2.2, p.1.2.2)) := by
    refine Fintype.sum_bijective
      (fun p : Slot × FormSlot => ((p.2.1, p.2.2, p.1.2.2), (p.1.1, p.1.2.1)))
      (Function.Involutive.bijective fun p => rfl) _ _ ?_
    rintro ⟨⟨a, b, k⟩, ⟨a', b'⟩⟩
    dsimp only
    ring
  rw [hin, hin]
  simp only [formAct_apply, Finset.sum_mul, Finset.mul_sum]
  simpa only [Fintype.sum_prod_type] using key

#print axioms inner_formAct
#print axioms formAct_formAct

end KWPotentialSymmetry

end

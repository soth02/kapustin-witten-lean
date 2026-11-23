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

/-! ## Lie-index action: linearity in the parameter -/

theorem lieAct_add_left (φ ψ : Fin 3 → ℝ) (x : ValueVec) :
    lieAct (φ + ψ) x = lieAct φ x + lieAct ψ x := by
  ext ⟨a, b, k⟩
  fin_cases k <;> simp [bracket] <;> ring

theorem lieAct_smul_left (c : ℝ) (φ : Fin 3 → ℝ) (x : ValueVec) :
    lieAct (c • φ) x = c • lieAct φ x := by
  ext ⟨a, b, k⟩
  fin_cases k <;> simp [bracket] <;> ring

theorem lieAct_zero_left (x : ValueVec) : lieAct (0 : Fin 3 → ℝ) x = 0 := by
  ext ⟨a, b, k⟩
  fin_cases k <;> simp [bracket]

theorem lieAct_sum_left {ι : Type} (s : Finset ι) (φ : ι → Fin 3 → ℝ) (x : ValueVec) :
    lieAct (∑ i ∈ s, φ i) x = ∑ i ∈ s, lieAct (φ i) x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [lieAct_zero_left]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lieAct_add_left, ih]

/-! ## Lie-index action: linearity in the vector -/

theorem lieAct_add_right (φ : Fin 3 → ℝ) (x x' : ValueVec) :
    lieAct φ (x + x') = lieAct φ x + lieAct φ x' := by
  ext ⟨a, b, k⟩
  fin_cases k <;> simp [bracket] <;> ring

theorem lieAct_smul_right (φ : Fin 3 → ℝ) (c : ℝ) (x : ValueVec) :
    lieAct φ (c • x) = c • lieAct φ x := by
  ext ⟨a, b, k⟩
  fin_cases k <;> simp [bracket] <;> ring

/-! ## Commutation with the form-slot action -/

theorem formAct_lieAct (M : Fin 8 → Fin 8 → ℝ) (φ : Fin 3 → ℝ) (x : ValueVec) :
    formAct M (lieAct φ x) = lieAct φ (formAct M x) := by
  ext ⟨a, b, k⟩
  simp only [formAct_apply, lieAct_apply]
  fin_cases k <;>
    simp [bracket, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, sub_mul, mul_comm,
      mul_left_comm, mul_assoc]

/-! ## Skew-adjointness -/

theorem inner_lieAct (φ : Fin 3 → ℝ) (x x' : ValueVec) :
    ⟪lieAct φ x, x'⟫_ℝ = -⟪x, lieAct φ x'⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_neg_distrib]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  simp only [Fin.sum_univ_three, lieAct_apply, bracket]
  simp [Fin.sum_univ_three, bracket]
  ring

end KWPotentialSymmetry

end

#print axioms KWPotentialSymmetry.inner_lieAct
#print axioms KWPotentialSymmetry.formAct_lieAct

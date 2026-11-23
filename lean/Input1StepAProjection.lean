import Input1CoreTransforms027
import Input1StepANablaXi066

set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1StepAProjection

/-- Retain the complete Lie-algebra factors indexed 2 and 7. -/
noncomputable def P27 : V →L[ℝ] V :=
  signedFactors (fun r => if r = 2 ∨ r = 7 then 1 else 0) id

theorem P27_apply (v : V) (r : Fin 8) (j : Fin 3) :
    P27 v (r,j) = if r = 2 ∨ r = 7 then v (r,j) else 0 := by
  by_cases h : r = 2 ∨ r = 7 <;> simp [P27, h]

theorem P27_eq_zero_iff (v : V) :
    P27 v = 0 ↔ (∀ j : Fin 3, v (2,j) = 0) ∧ (∀ j : Fin 3, v (7,j) = 0) := by
  constructor
  · intro h
    constructor <;> intro j
    · simpa [P27_apply] using congrArg (fun w : V => w (2,j)) h
    · simpa [P27_apply] using congrArg (fun w : V => w (7,j)) h
  · rintro ⟨h2,h7⟩
    ext ⟨r,j⟩
    by_cases h : r = 2 ∨ r = 7
    · rcases h with rfl | rfl <;> simp [P27_apply, h2, h7]
    · simp [P27_apply, h]

theorem P27_idem (v : V) : P27 (P27 v) = P27 v := by
  ext ⟨r,j⟩
  by_cases h : r = 2 ∨ r = 7 <;> simp [P27_apply, h]

theorem P27_self_adjoint (v w : V) : ⟪P27 v,w⟫_ℝ = ⟪v,P27 w⟫_ℝ := by
  simp only [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  rintro ⟨r,j⟩ _
  by_cases h : r = 2 ∨ r = 7 <;> simp [P27_apply,h]

theorem P27_orthogonal (v w : V) : ⟪P27 v, w - P27 w⟫_ℝ = 0 := by
  rw [P27_self_adjoint, map_sub, P27_idem, sub_self, inner_zero_right]

theorem norm_P27_le (v : V) : ‖P27 v‖ ≤ ‖v‖ := by
  have he := norm_add_sq_real (P27 v) (v - P27 v)
  have hv : P27 v + (v - P27 v) = v := by abel
  rw [P27_orthogonal, hv, mul_zero, add_zero] at he
  nlinarith [sq_nonneg ‖v - P27 v‖, norm_nonneg v, norm_nonneg (P27 v)]

theorem diagonalAd_P27 (a : Space) (v : V) :
    diagonalAd a (P27 v) = P27 (diagonalAd a v) :=
  Input1StepAAdAlg066.diagonalAd_signedFactors _ _ a v

theorem nablaCartesian_P27 (f : Space → V) (q : Space) (j : Fin 3)
    (hf : DifferentiableAt ℝ f q) :
    nablaCartesian (fun x => P27 (f x)) q j = P27 (nablaCartesian f q j) :=
  Input1StepANablaXi066.nabla_map P27 diagonalAd_P27 f q j hf

noncomputable def projectedCore (eta : Core) : Core := Input1CoreTransforms027.transform P27 eta

theorem projectedCore_value (eta : Core) (p : Sphere) :
    (projectedCore eta).val p = P27 (eta.val p) := rfl

theorem nablaS_P27 (eta : Core) (p : Sphere) (j : Fin 3) :
    nablaS (projectedCore eta) p j = P27 (nablaS eta p j) := by
  obtain ⟨z, hv, hd⟩ := Input1CoreTransforms027.core_linear_transform P27
    (fun a v => (diagonalAd_P27 a v).symm) eta
  have hz : z = projectedCore eta := Subtype.ext (funext hv)
  exact hz ▸ hd p j

/-- The angular energy is the original integral of the sum of three squared derivative norms. -/
theorem projectedCore_energy_le (eta : Core) : energy2 (projectedCore eta) ≤ energy2 eta := by
  apply integral_mono (energy2_integrable _) (energy2_integrable _)
  intro p
  apply Finset.sum_le_sum
  intro j _
  rw [nablaS_P27]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_P27_le _) 2

end Input1StepAProjection
#print axioms Input1StepAProjection.projectedCore_energy_le

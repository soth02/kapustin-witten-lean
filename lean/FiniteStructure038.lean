/-
Packet 038, part 4: the ACTUAL finite operator structure of `A` and `B = A ∘ M`.

Everything here is stated about the LITERAL accepted objects
`KWSingular035.M` and `KWSingular035.A x = formAct (K 2) x - n 2 • gammaFiber n x`.
No model matrix, no spectral hypothesis, no new axiom.

Contents:
* `A_expand` / `A_as_sum`  : `A n = ∑_j (δ_{j2} - n₂ n_j) K_j`, the reindexing of the written route.
* `A_M_anticomm`           : `A n ∘ M n = - M n ∘ A n`   (from the accepted `K_M_anticomm`).
* `A_sq`                   : `A n ∘ A n = -(1 - n₂²) • id` on the unit sphere (Clifford).
* `B_symm`, `B_sq`, `B_commutes_Msq`, `inner_B_sq`, `norm_B_sq`.
* `control_A_sq_coefficient` : a discriminating control refuting the mutated coefficient
  `-(1 - 2 n₂²)` at an explicit actual unit vector and an explicit actual nonzero fiber vector.
-/
import SingularEnergy037

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

namespace KWStruct038C

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B KWSingular037
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 0. The Clifford relations of the actual `K j`, in usable directed form -/

/-- `K_j² = -1` on the actual value fiber. -/
theorem K_sq (j : Fin 3) (z : ValueVec) : formAct (K j) (formAct (K j) z) = -z := by
  have h := KWPotentialSymmetry.formAct_K_K_anticomm j j z
  rw [if_pos rfl] at h
  have h2 : (2 : ℝ) • formAct (K j) (formAct (K j) z) = (2 : ℝ) • (-z) := by
    rw [two_smul, h, smul_neg, ← neg_smul]
  exact smul_right_injective ValueVec (by norm_num : (2 : ℝ) ≠ 0) h2

/-- Distinct `K`'s anticommute on the actual value fiber. -/
theorem K_off (k j : Fin 3) (hkj : k ≠ j) (z : ValueVec) :
    formAct (K k) (formAct (K j) z) = - formAct (K j) (formAct (K k) z) := by
  have h := KWPotentialSymmetry.formAct_K_K_anticomm k j z
  rw [if_neg hkj] at h
  rw [eq_neg_iff_add_eq_zero]
  exact h

/-! ## 1. The actual `A` as an explicit combination of the actual `K j` -/

/-- **`A n = ∑_j (δ_{j2} - n₂ n_j) K_j`, expanded.**  Literal unfolding of `KWSingular035.A`. -/
theorem A_expand (n : E3) (z : ValueVec) :
    A n z = (-(n 2 * n 0)) • formAct (K 0) z + (-(n 2 * n 1)) • formAct (K 1) z
      + (1 - n 2 * n 2) • formAct (K 2) z := by
  simp only [KWSingular035.A, KWAngularOperator.gammaFiber, Fin.sum_univ_three, smul_add,
    smul_smul]
  module

/-- The same statement in the written route's summed form with `a j = δ_{j2} - n₂ n_j`. -/
theorem A_as_sum (n : E3) (z : ValueVec) :
    A n z = ∑ j : Fin 3, ((if j = 2 then (1 : ℝ) else 0) - n 2 * n j) • formAct (K j) z := by
  rw [A_expand n z, Fin.sum_univ_three]
  simp only [show ((0 : Fin 3) = 2) = False from by simp,
    show ((1 : Fin 3) = 2) = False from by simp,
    show ((2 : Fin 3) = 2) = True from by simp, if_true, if_false]
  module

theorem A_smul (n : E3) (c : ℝ) (x : ValueVec) : A n (c • x) = c • A n x := by
  rw [A_expand n (c • x), A_expand n x]
  simp only [KWPotentialSymmetry.formAct_smul, smul_add, smul_smul]
  module

theorem A_neg (n : E3) (x : ValueVec) : A n (-x) = - A n x := by
  have h := A_smul n (-1 : ℝ) x
  simpa using h

/-- **`A n` is skew-adjoint** (each actual `K j` is). -/
theorem A_skew (n : E3) (x y : ValueVec) : ⟪A n x, y⟫_ℝ = -⟪x, A n y⟫_ℝ := by
  rw [A_expand n x, A_expand n y]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    KWPotentialSymmetry.inner_formAct_K]
  ring

theorem M_neg (n : E3) (x : ValueVec) : M n (-x) = - M n x := by
  have h := KWSingular037.M_smul n (-1 : ℝ) x
  simpa using h

/-! ## 2. Target 1 : `A` anticommutes with `M` -/

/-- **`A n (M n z) = - M n (A n z)`.**  `A n` is a real combination of the `K j`, each of which
anticommutes with the actual singular block `M n` (accepted `KWSingular035B.K_M_anticomm`). -/
theorem A_M_anticomm (n : E3) (z : ValueVec) : A n (M n z) = - M n (A n z) := by
  rw [A_expand n (M n z), A_expand n z]
  simp only [KWSingular035B.K_M_anticomm, KWSingular037.M_add, KWSingular037.M_smul, smul_neg,
    neg_add]

/-- The mirrored form used repeatedly below. -/
theorem M_A_anticomm (n : E3) (z : ValueVec) : M n (A n z) = - A n (M n z) := by
  rw [A_M_anticomm n z, neg_neg]

/-! ## 3. Target 2 : the square of the actual `A` -/

theorem norm_sq_E3 (n : E3) : ‖n‖ ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three, sq_abs]

/-- The coefficient sum `∑_j a_j²` of the written route, with NO sphere hypothesis. -/
theorem A_sq_raw (n : E3) (z : ValueVec) :
    A n (A n z) =
      (-((n 2 * n 0) ^ 2 + (n 2 * n 1) ^ 2 + (1 - n 2 * n 2) ^ 2)) • z := by
  have h01 := K_off 0 1 (by decide) z
  have h02 := K_off 0 2 (by decide) z
  have h12 := K_off 1 2 (by decide) z
  rw [A_expand n (A n z), A_expand n z]
  simp only [KWPotentialSymmetry.formAct_add, KWPotentialSymmetry.formAct_smul, K_sq, h01, h02,
    h12, smul_neg]
  module

/-- **`A n ∘ A n = -(1 - n₂²) • id` on the unit sphere.** -/
theorem A_sq (n : E3) (hn : ‖n‖ = 1) (z : ValueVec) :
    A n (A n z) = (-(1 - n 2 ^ 2)) • z := by
  have hnorm := norm_sq_E3 n
  rw [hn] at hnorm
  rw [A_sq_raw n z]
  congr 1
  linear_combination (n 2 ^ 2) * hnorm

/-! ## 4. The composite `B n = A n ∘ M n` -/

/-- `B n = A n ∘ M n`, the operator of the written route (own copy, not imported). -/
noncomputable def B (n : E3) (z : ValueVec) : ValueVec := A n (M n z)

/-- **Target 3 : `B n` is SELF-adjoint**, although `A n` is skew and `M n` is symmetric:
the anticommutator supplies the missing sign. -/
theorem B_symm (n : E3) (z y : ValueVec) : ⟪B n z, y⟫_ℝ = ⟪z, B n y⟫_ℝ := by
  simp only [B]
  rw [A_skew n (M n z) y, KWSingular035I.M_selfAdjoint n z (A n y), M_A_anticomm n y,
    inner_neg_right, neg_neg]

/-- **Target 4 : `B n ∘ B n = (1 - n₂²) • (M n ∘ M n)` on the unit sphere.** -/
theorem B_sq (n : E3) (hn : ‖n‖ = 1) (z : ValueVec) :
    B n (B n z) = (1 - n 2 ^ 2) • M n (M n z) := by
  simp only [B]
  rw [M_A_anticomm n (M n z), A_neg, A_sq n hn (M n (M n z))]
  module

/-- **Target 5 : `B n` commutes with `M n ∘ M n`.** -/
theorem B_commutes_Msq (n : E3) (z : ValueVec) :
    B n (M n (M n z)) = M n (M n (B n z)) := by
  simp only [B]
  rw [A_M_anticomm n (M n (M n z)), A_M_anticomm n (M n z), M_neg, neg_neg]

/-- **Target 6a : the Cauchy–Schwarz-ready diagonal identity.** -/
theorem inner_B_sq (n : E3) (z : ValueVec) : ⟪z, B n (B n z)⟫_ℝ = ‖B n z‖ ^ 2 := by
  rw [← B_symm n z (B n z), real_inner_self_eq_norm_sq]

/-- **Target 6b : `‖B n z‖² = (1 - n₂²) ‖M n z‖²` on the unit sphere.** -/
theorem norm_B_sq (n : E3) (hn : ‖n‖ = 1) (z : ValueVec) :
    ‖B n z‖ ^ 2 = (1 - n 2 ^ 2) * ‖M n z‖ ^ 2 := by
  rw [← inner_B_sq n z, B_sq n hn z, real_inner_smul_right,
    ← KWSingular035I.M_selfAdjoint n z (M n z), real_inner_self_eq_norm_sq]

/-! ## 4b. The same facts in the written route's `s = n₀² + n₁²` form -/

theorem sPar_eq (n : E3) (hn : ‖n‖ = 1) : n 0 ^ 2 + n 1 ^ 2 = 1 - n 2 ^ 2 := by
  have h := norm_sq_E3 n
  rw [hn] at h
  linarith

theorem sPar_nonneg_of_sphere (n : E3) (hn : ‖n‖ = 1) : 0 ≤ 1 - n 2 ^ 2 := by
  rw [← sPar_eq n hn]; positivity

/-- `‖B n z‖² = s ‖M n z‖²` with `s = n₀² + n₁²`. -/
theorem norm_B_sq_sPar (n : E3) (hn : ‖n‖ = 1) (z : ValueVec) :
    ‖B n z‖ ^ 2 = (n 0 ^ 2 + n 1 ^ 2) * ‖M n z‖ ^ 2 := by
  rw [sPar_eq n hn]; exact norm_B_sq n hn z

/-- `‖B n z‖ = √(1 - n₂²) ‖M n z‖`. -/
theorem norm_B (n : E3) (hn : ‖n‖ = 1) (z : ValueVec) :
    ‖B n z‖ = Real.sqrt (1 - n 2 ^ 2) * ‖M n z‖ := by
  have hs := sPar_nonneg_of_sphere n hn
  have h := norm_B_sq n hn z
  have h2 : Real.sqrt (‖B n z‖ ^ 2) = Real.sqrt ((1 - n 2 ^ 2) * ‖M n z‖ ^ 2) := by rw [h]
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hs, Real.sqrt_sq (norm_nonneg _)] at h2

/-- **The Cauchy–Schwarz-ready estimate on the actual cross term.**  This is the exact bound the
`SixthTarget` consumer needs against `‖M n z‖² + n₂²/6 ‖z‖²`; it carries no positivity or
spectral hypothesis beyond `‖n‖ = 1`. -/
theorem inner_B_le (n : E3) (hn : ‖n‖ = 1) (z : ValueVec) :
    ⟪z, B n z⟫_ℝ ≤ Real.sqrt (1 - n 2 ^ 2) * (‖z‖ * ‖M n z‖) := by
  have hcs := real_inner_le_norm z (B n z)
  rw [norm_B n hn z] at hcs
  calc ⟪z, B n z⟫_ℝ ≤ ‖z‖ * (Real.sqrt (1 - n 2 ^ 2) * ‖M n z‖) := hcs
    _ = Real.sqrt (1 - n 2 ^ 2) * (‖z‖ * ‖M n z‖) := by ring

/-! ## 5. Discriminating control on the `A²` coefficient -/

/-- The explicit north-pole direction `(0,0,1)` as an actual element of `E3`. -/
noncomputable def axisN : E3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1]

theorem axisN_zero : axisN 0 = 0 := rfl
theorem axisN_one : axisN 1 = 0 := rfl
theorem axisN_two : axisN 2 = 1 := rfl

theorem axisN_norm : ‖axisN‖ = 1 := by
  have h := norm_sq_E3 axisN
  rw [axisN_zero, axisN_one, axisN_two] at h
  norm_num at h
  rcases h with h | h
  · exact h
  · have hnn := norm_nonneg axisN
    linarith

/-- One explicit nonzero actual fiber vector: the slot `(0,0,2)`. -/
noncomputable def e0 : ValueVec := EuclideanSpace.single ((0, 0, 2) : Slot) (1 : ℝ)

theorem e0_ne_zero : e0 ≠ 0 := by
  intro h
  have h1 : e0 ((0, 0, 2) : Slot) = 1 := by
    simp [e0, EuclideanSpace.single_apply]
  rw [h] at h1
  simp at h1

/-- At the north pole the actual `A` is identically zero: `1 - n₂² = 0` there. -/
theorem A_axis_zero (z : ValueVec) : A axisN z = 0 := by
  rw [A_expand axisN z, axisN_zero, axisN_one, axisN_two]
  norm_num

/-- **Discriminating control.**  The MUTATED coefficient `-(1 - 2 n₂²)` in place of the proved
`-(1 - n₂²)` is FALSE at an explicit actual unit direction and an explicit actual nonzero fiber
vector: at the north pole the actual `A² = 0`, while the mutant asserts `A² z = z`. -/
theorem control_A_sq_coefficient :
    ∃ (n : E3) (z : ValueVec), ‖n‖ = 1 ∧ A n (A n z) ≠ (-(1 - 2 * n 2 ^ 2)) • z := by
  refine ⟨axisN, e0, axisN_norm, ?_⟩
  have h0 : A axisN (A axisN e0) = 0 := by simp only [A_axis_zero]
  have h1 : (-(1 - 2 * axisN 2 ^ 2)) • e0 = e0 := by
    rw [axisN_two]; norm_num
  rw [h0, h1]
  exact fun h => e0_ne_zero h.symm

/-- The control's statement is not vacuous by accident: the proved coefficient DOES hold there. -/
theorem A_sq_axis_actual (z : ValueVec) : A axisN (A axisN z) = (-(1 - axisN 2 ^ 2)) • z := by
  rw [A_sq axisN axisN_norm z]

/-! ## 6. Non-vacuity of the actual `A` -/

theorem A_zero (n : E3) : A n (0 : ValueVec) = 0 := by
  have h := A_smul n (0 : ℝ) (0 : ValueVec)
  simpa using h

/-- The explicit equatorial direction `(1,0,0)`, where `1 - n₂² = 1`. -/
noncomputable def axisX : E3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]

theorem axisX_zero : axisX 0 = 1 := rfl
theorem axisX_one : axisX 1 = 0 := rfl
theorem axisX_two : axisX 2 = 0 := rfl

theorem axisX_norm : ‖axisX‖ = 1 := by
  have h := norm_sq_E3 axisX
  rw [axisX_zero, axisX_one, axisX_two] at h
  norm_num at h
  rcases h with h | h
  · exact h
  · have hnn := norm_nonneg axisX
    linarith

/-- **The actual `A` is not the zero operator.**  At the equatorial direction `(1,0,0)` the proved
square `A² = -(1 - n₂²) • id = -id` is injective, so `A` cannot kill the explicit nonzero fiber
vector `e0`.  Hence `A_sq`, `A_M_anticomm` and `B_symm` are not statements about a zero map. -/
theorem A_not_vacuous :
    ∃ (n : E3) (z : ValueVec), ‖n‖ = 1 ∧ z ≠ 0 ∧ A n z ≠ 0 := by
  refine ⟨axisX, e0, axisX_norm, e0_ne_zero, ?_⟩
  intro h
  have h2 : A axisX (A axisX e0) = (-(1 - axisX 2 ^ 2)) • e0 := A_sq axisX axisX_norm e0
  rw [h, A_zero, axisX_two] at h2
  apply e0_ne_zero
  have h3 : (0 : ValueVec) = -e0 := by
    rw [h2]; norm_num
  have h4 : e0 = -(0 : ValueVec) := by rw [h3, neg_neg]
  rw [h4, neg_zero]

end KWStruct038C

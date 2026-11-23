/-
Packet 035, helper B: structural algebra of the singular potential fiber block `M n`.

Contents:
* T1  `M_affine`      : `M n x = Mc x + n 0 • M0 x + n 1 • M1 x` (affine in `n`),
                        with the literal seed bridges `seedPhiSing_zero/one/two/three`.
* T2  `inner_M_symm`  : `M n` is self-adjoint on the fiber Hilbert space.
* T3  `K_M_anticomm`  : `K j` anticommutes with `M n`.
* T4  `inner_K_M_symm`: `K j ∘ M n` is self-adjoint.
* T5  `dM_eq_of_affine`, `inner_dM_symm`, `inner_K_dM_symm`.

Everything is proved from the accepted suppliers of review 018 (`FormAdjoint`, `LieAdjoint`,
`PotentialSymmetry`) and the frozen interface `SingularInterface` of this packet.
-/
import SingularInterface

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSingular035B

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034
open KWSingular035
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 0. Literal unfoldings of the frozen abbreviations (rfl) -/

theorem Mc_def (x : ValueVec) : Mc x = formAct (N 0) (lieAct ![1, 0, 0] x) := rfl

theorem M0_def (x : ValueVec) :
    M0 x = formAct (N 1) (lieAct ![0, 1, 0] x) + formAct (N 2) (lieAct ![0, 0, 1] x) := rfl

theorem M1_def (x : ValueVec) :
    M1 x = formAct (N 1) (lieAct ![0, 0, 1] x) + formAct (N 2) (lieAct ![0, -1, 0] x) := rfl

/-! ## 1. The literal seed bridges (index convention audit) -/

theorem seedPhiSing_zero (n : E3) : seedPhiSing n 0 = ![1, 0, 0] := rfl

theorem seedPhiSing_one (n : E3) : seedPhiSing n 1 = ![0, n 0, n 1] := rfl

theorem seedPhiSing_two (n : E3) : seedPhiSing n 2 = ![0, -(n 1), n 0] := rfl

theorem seedPhiSing_three (n : E3) : seedPhiSing n 3 = ![0, 0, 0] := rfl

/-! ## 2. The two elementary splittings of the seed rows -/

theorem seed_row_one_split (n : E3) :
    ![0, n 0, n 1] = n 0 • (![0, 1, 0] : Fin 3 → ℝ) + n 1 • (![0, 0, 1] : Fin 3 → ℝ) := by
  funext k; fin_cases k <;> simp

theorem seed_row_two_split (n : E3) :
    ![0, -(n 1), n 0] = n 0 • (![0, 0, 1] : Fin 3 → ℝ) + n 1 • (![0, -1, 0] : Fin 3 → ℝ) := by
  funext k; fin_cases k <;> simp

theorem seed_row_three_zero : (![0, 0, 0] : Fin 3 → ℝ) = (0 : Fin 3 → ℝ) := by
  funext k; fin_cases k <;> simp

/-! ## 3. T1 : the affine expansion of the singular block -/

theorem M_affine (n : E3) (x : ValueVec) : M n x = Mc x + n 0 • M0 x + n 1 • M1 x := by
  rw [M_def, Fin.sum_univ_four, seedPhiSing_zero, seedPhiSing_one, seedPhiSing_two,
    seedPhiSing_three, seed_row_one_split, seed_row_two_split, seed_row_three_zero,
    Mc_def, M0_def, M1_def]
  simp only [KWPotentialSymmetry.lieAct_add_left, KWPotentialSymmetry.lieAct_smul_left, KWPotentialSymmetry.lieAct_zero_left, KWPotentialSymmetry.formAct_add, KWPotentialSymmetry.formAct_smul,
    KWPotentialSymmetry.formAct_zero, smul_add]
  abel

/-! ## 4. The two building blocks: `N i ∘ ad φ` is symmetric and anticommutes with `K k` -/

/-- Two skew signs cancel: `N i ∘ ad φ` is a *symmetric* fiber operator. -/
theorem inner_NLie_symm (i : Fin 4) (φ : Fin 3 → ℝ) (x x' : ValueVec) :
    ⟪formAct (N i) (lieAct φ x), x'⟫_ℝ = ⟪x, formAct (N i) (lieAct φ x')⟫_ℝ := by
  rw [inner_formAct_N, inner_lieAct, neg_neg, formAct_lieAct]

/-- `K k` anticommutes with `N i ∘ ad φ` (the Lie action commutes with every form action). -/
theorem K_NLie_anticomm (k : Fin 3) (i : Fin 4) (φ : Fin 3 → ℝ) (x : ValueVec) :
    formAct (K k) (formAct (N i) (lieAct φ x))
      = - formAct (N i) (lieAct φ (formAct (K k) x)) := by
  rw [add_eq_zero_iff_eq_neg.mp (formAct_K_N_anticomm k i (lieAct φ x)), formAct_lieAct]

/-! ## 5. T2 : self-adjointness of the singular block -/

theorem inner_M_symm (n : E3) (x x' : ValueVec) : ⟪M n x, x'⟫_ℝ = ⟪x, M n x'⟫_ℝ := by
  rw [M_def, M_def, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i _ => inner_NLie_symm i (seedPhiSing n i) x x'

theorem inner_M0_symm (x x' : ValueVec) : ⟪M0 x, x'⟫_ℝ = ⟪x, M0 x'⟫_ℝ := by
  rw [M0_def, M0_def, inner_add_left, inner_add_right, inner_NLie_symm, inner_NLie_symm]

theorem inner_M1_symm (x x' : ValueVec) : ⟪M1 x, x'⟫_ℝ = ⟪x, M1 x'⟫_ℝ := by
  rw [M1_def, M1_def, inner_add_left, inner_add_right, inner_NLie_symm, inner_NLie_symm]

/-! ## 6. T3 : anticommutation with each `K j` -/

theorem K_M_anticomm (j : Fin 3) (n : E3) (x : ValueVec) :
    formAct (K j) (M n x) = - M n (formAct (K j) x) := by
  rw [M_def, M_def, KWPotentialSymmetry.formAct_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => K_NLie_anticomm j i (seedPhiSing n i) x

theorem K_M0_anticomm (k : Fin 3) (x : ValueVec) :
    formAct (K k) (M0 x) = - M0 (formAct (K k) x) := by
  rw [M0_def, M0_def, KWPotentialSymmetry.formAct_add, K_NLie_anticomm, K_NLie_anticomm, neg_add]

theorem K_M1_anticomm (k : Fin 3) (x : ValueVec) :
    formAct (K k) (M1 x) = - M1 (formAct (K k) x) := by
  rw [M1_def, M1_def, KWPotentialSymmetry.formAct_add, K_NLie_anticomm, K_NLie_anticomm, neg_add]

/-! ## 7. T4 : symmetry of `K j ∘ M n` -/

theorem inner_K_M_symm (j : Fin 3) (n : E3) (x x' : ValueVec) :
    ⟪formAct (K j) (M n x), x'⟫_ℝ = ⟪x, formAct (K j) (M n x')⟫_ℝ := by
  rw [inner_formAct_K, inner_M_symm]
  have h : M n (formAct (K j) x') = - formAct (K j) (M n x') := by
    rw [K_M_anticomm, neg_neg]
  rw [h, inner_neg_right, neg_neg]

/-! ## 8. T5 : the `dM` coefficient bridge -/

/-- (a) `dM` restated with the two literal radius-free coefficients `δ_{jk} - n_j n_k`. -/
theorem dM_eq_of_affine (j : Fin 3) (n : E3) (x : ValueVec) :
    dM j n x = ((if j = 0 then (1 : ℝ) else 0) - n j * n 0) • M0 x
      + ((if j = 1 then (1 : ℝ) else 0) - n j * n 1) • M1 x := rfl

/-- (b) `dM j n` is self-adjoint. -/
theorem inner_dM_symm (j : Fin 3) (n : E3) (x x' : ValueVec) :
    ⟪dM j n x, x'⟫_ℝ = ⟪x, dM j n x'⟫_ℝ := by
  rw [dM_eq_of_affine, dM_eq_of_affine, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    inner_M0_symm, inner_M1_symm]

theorem K_dM_anticomm (k j : Fin 3) (n : E3) (x : ValueVec) :
    formAct (K k) (dM j n x) = - dM j n (formAct (K k) x) := by
  rw [dM_eq_of_affine, dM_eq_of_affine, KWPotentialSymmetry.formAct_add, KWPotentialSymmetry.formAct_smul, KWPotentialSymmetry.formAct_smul,
    K_M0_anticomm, K_M1_anticomm, smul_neg, smul_neg, neg_add]

/-- (c) `K k ∘ dM j n` is self-adjoint. -/
theorem inner_K_dM_symm (j k : Fin 3) (n : E3) (x x' : ValueVec) :
    ⟪formAct (K k) (dM j n x), x'⟫_ℝ = ⟪x, formAct (K k) (dM j n x')⟫_ℝ := by
  rw [inner_formAct_K, inner_dM_symm]
  have h : dM j n (formAct (K k) x') = - formAct (K k) (dM j n x') := by
    rw [K_dM_anticomm, neg_neg]
  rw [h, inner_neg_right, neg_neg]


end KWSingular035B

/-
Packet 042, helper A: the *unit* operator bound `‖R042 n x‖ ≤ ‖x‖` for the regular remainder
`KWFull042.R042` frozen in `RInterface042`.

Route (no new axioms, no new definitions):
* `R042_expand` reduces the remainder to `n₂ K₀ L − n₁ K₁ L + n₃ N₀ L` acting on the single Lie
  contraction `L = L042 x = lieAct ![1,0,0] x` (zero-based Lean indices `n 1, n 0, n 2`).
* The three surviving generators are pairwise *anticommuting fiber isometries*, so the three
  images `K₀ L, K₁ L, N₀ L` are pairwise orthogonal and all of norm `‖L‖`.  Both facts are
  derived here from accepted inputs: `KWCBound041.norm_formAct_K`,
  `KWCBound041.norm_formAct_N_of_sq` with `KWClifford039.formAct_N0_sq`, the accepted
  skew-adjointness `KWPotentialSymmetry.inner_formAct_K / inner_formAct_N` and the accepted
  anticommutators `KWPotentialSymmetry.formAct_K_K_anticomm / formAct_K_N_anticomm`.
  Each of the three cross terms is PROVED below, never assumed.
* Hence `‖R042 n x‖² = (n₀²+n₁²+n₂²)‖L‖² = ‖L‖²` on the unit sphere, and
  `‖L‖ ≤ ‖x‖` by `KWCBound041.norm_lieAct_le_one` since `∑ ![1,0,0]ₖ² = 1 ≤ 1`.

The constant is exactly `1`: the remainder is a contraction, not merely bounded.
-/
import RInterface042

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWRBound042

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWFull042
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. Diagonal terms: the three surviving generators are fiber isometries -/

/-- `⟪K_j z, K_j z⟫ = ⟪z, z⟫`, from the accepted isometry `KWCBound041.norm_formAct_K`. -/
theorem inner_self_K (j : Fin 3) (z : ValueVec) :
    ⟪formAct (K j) z, formAct (K j) z⟫_ℝ = ⟪z, z⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, KWCBound041.norm_formAct_K]

/-- `⟪N₀ z, N₀ z⟫ = ⟪z, z⟫`, from `KWCBound041.norm_formAct_N_of_sq` fed with the accepted
review-039 square `KWClifford039.formAct_N0_sq`. -/
theorem inner_self_N0 (z : ValueVec) :
    ⟪formAct (N 0) z, formAct (N 0) z⟫_ℝ = ⟪z, z⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    KWCBound041.norm_formAct_N_of_sq KWClifford039.formAct_N0_sq]

/-! ## 2. Cross terms: proved zero, one anticommutator each -/

/-- **First cross term.**  `2⟪K₀ z, K₁ z⟫ = ⟪K₀ z, K₁ z⟫ + ⟪K₁ z, K₀ z⟫ = −⟪z, (K₀K₁+K₁K₀) z⟫ = 0`
by skew-adjointness and the off-diagonal `K`–`K` anticommutator. -/
theorem cross_K0_K1 (z : ValueVec) :
    ⟪formAct (K 0) z, formAct (K 1) z⟫_ℝ = 0 := by
  have hsym : ⟪formAct (K 0) z, formAct (K 1) z⟫_ℝ
      = ⟪formAct (K 1) z, formAct (K 0) z⟫_ℝ := real_inner_comm _ _
  have h1 : ⟪formAct (K 0) z, formAct (K 1) z⟫_ℝ
      = -⟪z, formAct (K 0) (formAct (K 1) z)⟫_ℝ :=
    KWPotentialSymmetry.inner_formAct_K 0 z (formAct (K 1) z)
  have h2 : ⟪formAct (K 1) z, formAct (K 0) z⟫_ℝ
      = -⟪z, formAct (K 1) (formAct (K 0) z)⟫_ℝ :=
    KWPotentialSymmetry.inner_formAct_K 1 z (formAct (K 0) z)
  have hac : formAct (K 0) (formAct (K 1) z) + formAct (K 1) (formAct (K 0) z) = 0 := by
    have h := KWPotentialSymmetry.formAct_K_K_anticomm 0 1 z
    rw [if_neg (by decide : ¬ ((0 : Fin 3) = 1))] at h
    exact h
  have h3 : ⟪z, formAct (K 0) (formAct (K 1) z) + formAct (K 1) (formAct (K 0) z)⟫_ℝ = 0 := by
    rw [hac, inner_zero_right]
  rw [inner_add_right] at h3
  linarith

/-- **`K`–`N` cross terms.**  Same pattern with the accepted `K`–`N` anticommutator. -/
theorem cross_K_N (k : Fin 3) (i : Fin 4) (z : ValueVec) :
    ⟪formAct (K k) z, formAct (N i) z⟫_ℝ = 0 := by
  have hsym : ⟪formAct (K k) z, formAct (N i) z⟫_ℝ
      = ⟪formAct (N i) z, formAct (K k) z⟫_ℝ := real_inner_comm _ _
  have h1 : ⟪formAct (K k) z, formAct (N i) z⟫_ℝ
      = -⟪z, formAct (K k) (formAct (N i) z)⟫_ℝ :=
    KWPotentialSymmetry.inner_formAct_K k z (formAct (N i) z)
  have h2 : ⟪formAct (N i) z, formAct (K k) z⟫_ℝ
      = -⟪z, formAct (N i) (formAct (K k) z)⟫_ℝ :=
    KWPotentialSymmetry.inner_formAct_N i z (formAct (K k) z)
  have hac : formAct (K k) (formAct (N i) z) + formAct (N i) (formAct (K k) z) = 0 :=
    KWPotentialSymmetry.formAct_K_N_anticomm k i z
  have h3 : ⟪z, formAct (K k) (formAct (N i) z) + formAct (N i) (formAct (K k) z)⟫_ℝ = 0 := by
    rw [hac, inner_zero_right]
  rw [inner_add_right] at h3
  linarith

/-- Mirrored first cross term (real inner product is symmetric). -/
theorem cross_K1_K0 (z : ValueVec) :
    ⟪formAct (K 1) z, formAct (K 0) z⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact cross_K0_K1 z

/-- Mirrored `K`–`N` cross terms. -/
theorem cross_N_K (k : Fin 3) (i : Fin 4) (z : ValueVec) :
    ⟪formAct (N i) z, formAct (K k) z⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact cross_K_N k i z

/-! ## 3. The orthogonal combination has the norm of its argument -/

/-- **Pythagoras for the three surviving generators.**  On the unit sphere the combination
`n₂ K₀ − n₁ K₁ + n₃ N₀` is a fiber isometry. -/
theorem norm_combo (n : E3) (hn2 : ∑ i : Fin 3, n i ^ 2 = 1) (z : ValueVec) :
    ‖n 1 • formAct (K 0) z - n 0 • formAct (K 1) z + n 2 • formAct (N 0) z‖ = ‖z‖ := by
  have hn3 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    rw [Fin.sum_univ_three] at hn2; linarith
  have hsq : ‖n 1 • formAct (K 0) z - n 0 • formAct (K 1) z + n 2 • formAct (N 0) z‖ ^ 2
      = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, inner_self_K, inner_self_N0,
      cross_K0_K1, cross_K1_K0, cross_K_N, cross_N_K, mul_zero, zero_mul,
      sub_zero, zero_sub, add_zero, zero_add, neg_zero]
    linear_combination (⟪z, z⟫_ℝ) * hn3
  have h3 : Real.sqrt (‖n 1 • formAct (K 0) z - n 0 • formAct (K 1) z
      + n 2 • formAct (N 0) z‖ ^ 2) = Real.sqrt (‖z‖ ^ 2) := by rw [hsq]
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h3

/-! ## 4. The bound -/

/-- **`‖R042 n x‖ ≤ ‖x‖`**: the regular remainder of the actual potential term is a contraction,
universally in the unit direction `n` and the fiber vector `x`. -/
theorem rBound042 : ∀ n : E3, ‖n‖ = 1 → ∀ x : ValueVec, ‖KWFull042.R042 n x‖ ≤ ‖x‖ := by
  intro n hn x
  have hn2 : ∑ i : Fin 3, n i ^ 2 = 1 := by
    have h : ‖n‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hφ : ∑ k : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) k ^ 2 ≤ 1 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val, Matrix.cons_val_succ,
      Matrix.tail_cons]
    norm_num
  have hLdef : KWFull042.L042 x = lieAct ![1, 0, 0] x := rfl
  have hL : ‖KWFull042.L042 x‖ ≤ ‖x‖ := by
    rw [hLdef]; exact KWCBound041.norm_lieAct_le_one hφ x
  rw [KWFull042.R042_expand, norm_combo n hn2 (KWFull042.L042 x)]
  exact hL

end KWRBound042

#print axioms KWRBound042.rBound042

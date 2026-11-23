/-
Packet 041, helper A: the universal operator bound `‖C n z‖ ≤ 18 ‖z‖` for the actual
cross-term fiber operator `KWSingular035.C`.

Route (packet-031 argument):
* `formAct (N i)` is a fiber isometry for `i = 0,1,2` (from review-039 `formAct_Ni_sq` and the
  accepted adjoint `KWPotentialSymmetry.inner_formAct_N`);
* `‖lieAct φ x‖^2 ≤ (∑ φ_k^2) ‖x‖^2` (slotwise Lagrange identity for the cross product);
* `‖M n z‖ ≤ 3 ‖z‖` through review-039 `M_compact`, since `∑ uSeed^2 = ∑ vSeed^2 = n0^2+n1^2 ≤ 1`;
* `‖M0 z‖, ‖M1 z‖ ≤ 2 ‖z‖`; the affine tangential coefficients have modulus ≤ 1, so
  `‖dM j n z‖ ≤ 4 ‖z‖` and the `K`-sum is ≤ `12 ‖z‖` (`norm_formAct_K`);
* `‖2 • Γ(n) (M n z)‖ = 2 ‖M n z‖ ≤ 6 ‖z‖` (`KWAngularOperator.gammaFiber_norm`).
-/
import ActualSixth040

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWCBound041

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B KWSingular037 KWFinite038
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 0. Euclidean slot bookkeeping -/

/-- The squared fiber norm as the slot sum. -/
theorem sq_norm_slots (x : ValueVec) : ‖x‖ ^ 2 = ∑ s : Slot, (x s) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-! ## 1. Sharp bound for the Lie action (Lagrange identity for the cross product) -/

/-- `‖φ × w‖² ≤ ‖φ‖² ‖w‖²` for the literal `bracket`. -/
theorem bracket_sq_le (φ w : Fin 3 → ℝ) :
    ∑ k : Fin 3, (bracket φ w k) ^ 2 ≤ (∑ k : Fin 3, φ k ^ 2) * ∑ k : Fin 3, w k ^ 2 := by
  simp only [Fin.sum_univ_three, bracket, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val, Matrix.cons_val_succ,
    Matrix.tail_cons]
  nlinarith [sq_nonneg (φ 0 * w 0 + φ 1 * w 1 + φ 2 * w 2)]

/-- **Sharp squared bound for `lieAct`.** -/
theorem lieAct_norm_sq_le (φ : Fin 3 → ℝ) (x : ValueVec) :
    ‖lieAct φ x‖ ^ 2 ≤ (∑ k : Fin 3, φ k ^ 2) * ‖x‖ ^ 2 := by
  rw [sq_norm_slots, sq_norm_slots]
  simp only [lieAct_apply, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  simpa using bracket_sq_le φ (fun m => x (a, b, m))

/-- **`lieAct φ` is a contraction whenever `∑ φ_k² ≤ 1`.** -/
theorem norm_lieAct_le_one {φ : Fin 3 → ℝ} (hφ : ∑ k : Fin 3, φ k ^ 2 ≤ 1) (x : ValueVec) :
    ‖lieAct φ x‖ ≤ ‖x‖ := by
  have hs : (∑ k : Fin 3, φ k ^ 2) * ‖x‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hφ (sq_nonneg _)
  rw [one_mul] at hs
  have h2 : ‖lieAct φ x‖ ^ 2 ≤ ‖x‖ ^ 2 := le_trans (lieAct_norm_sq_le φ x) hs
  have h3 := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h3

/-! ## 2. `formAct (N i)` is a fiber isometry -/

/-- Any `formAct M` with `M` antisymmetric and squaring to `-1` is a fiber isometry.  Stated
for the `N` family, whose adjoint is the accepted `KWPotentialSymmetry.inner_formAct_N`. -/
theorem norm_formAct_N_of_sq {i : Fin 4}
    (hsq : ∀ x : ValueVec, formAct (N i) (formAct (N i) x) = -x) (x : ValueVec) :
    ‖formAct (N i) x‖ = ‖x‖ := by
  have hinner : ⟪formAct (N i) x, formAct (N i) x⟫_ℝ = ⟪x, x⟫_ℝ := by
    rw [inner_formAct_N, hsq, inner_neg_right, neg_neg]
  have hsq2 : ‖formAct (N i) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
  have h3 : Real.sqrt (‖formAct (N i) x‖ ^ 2) = Real.sqrt (‖x‖ ^ 2) := by rw [hsq2]
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h3

/-- `N i ∘ ad φ` is a contraction for a sub-unit Lie seed. -/
theorem norm_N_lie_le {i : Fin 4}
    (hsq : ∀ x : ValueVec, formAct (N i) (formAct (N i) x) = -x)
    {φ : Fin 3 → ℝ} (hφ : ∑ k : Fin 3, φ k ^ 2 ≤ 1) (x : ValueVec) :
    ‖formAct (N i) (lieAct φ x)‖ ≤ ‖x‖ := by
  rw [norm_formAct_N_of_sq hsq]
  exact norm_lieAct_le_one hφ x

/-- `K j` squares to `-1` on the fiber (from the accepted `formAct_K_K_anticomm`). -/
theorem formAct_K_sq (j : Fin 3) (z : ValueVec) :
    formAct (K j) (formAct (K j) z) = -z := by
  have h := formAct_K_K_anticomm j j z
  rw [if_pos rfl] at h
  have h2 : (2 : ℝ) • formAct (K j) (formAct (K j) z) = (2 : ℝ) • (-z) := by
    rw [two_smul, h]; module
  exact smul_right_injective ValueVec (by norm_num : (2 : ℝ) ≠ 0) h2

/-- **`K j` is a fiber isometry.**  (Local copy: review-034 `PrincipalAlgebra` is not in the
`ActualSixth040` import chain, only `PrincipalInterface` is.) -/
theorem norm_formAct_K (j : Fin 3) (x : ValueVec) : ‖formAct (K j) x‖ = ‖x‖ := by
  have hinner : ⟪formAct (K j) x, formAct (K j) x⟫_ℝ = ⟪x, x⟫_ℝ := by
    rw [inner_formAct_K, formAct_K_sq, inner_neg_right, neg_neg]
  have hsq2 : ‖formAct (K j) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
  have h3 : Real.sqrt (‖formAct (K j) x‖ ^ 2) = Real.sqrt (‖x‖ ^ 2) := by rw [hsq2]
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h3

/-! ## 3. The affine blocks `M0`, `M1` and the potential block `M` -/

theorem norm_M0_le (z : ValueVec) : ‖M0 z‖ ≤ 2 * ‖z‖ := by
  have hd : M0 z = formAct (N 1) (lieAct ![0, 1, 0] z) + formAct (N 2) (lieAct ![0, 0, 1] z) := rfl
  have e1 : ∑ k : Fin 3, (![0, 1, 0] : Fin 3 → ℝ) k ^ 2 ≤ 1 := by
    simp [Fin.sum_univ_three]
  have e2 : ∑ k : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) k ^ 2 ≤ 1 := by
    simp [Fin.sum_univ_three]
  have t1 := norm_N_lie_le KWClifford039.formAct_N1_sq e1 z
  have t2 := norm_N_lie_le KWClifford039.formAct_N2_sq e2 z
  rw [hd]
  linarith [norm_add_le (formAct (N 1) (lieAct ![0, 1, 0] z))
    (formAct (N 2) (lieAct ![0, 0, 1] z)), t1, t2]

theorem norm_M1_le (z : ValueVec) : ‖M1 z‖ ≤ 2 * ‖z‖ := by
  have hd : M1 z = formAct (N 1) (lieAct ![0, 0, 1] z) + formAct (N 2) (lieAct ![0, -1, 0] z) := rfl
  have e1 : ∑ k : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) k ^ 2 ≤ 1 := by
    simp [Fin.sum_univ_three]
  have e2 : ∑ k : Fin 3, (![0, -1, 0] : Fin 3 → ℝ) k ^ 2 ≤ 1 := by
    simp [Fin.sum_univ_three]
  have t1 := norm_N_lie_le KWClifford039.formAct_N1_sq e1 z
  have t2 := norm_N_lie_le KWClifford039.formAct_N2_sq e2 z
  rw [hd]
  linarith [norm_add_le (formAct (N 1) (lieAct ![0, 0, 1] z))
    (formAct (N 2) (lieAct ![0, -1, 0] z)), t1, t2]

/-- **`‖M n z‖ ≤ 3 ‖z‖` for unit `n`.** -/
theorem norm_M_le {n : E3} (hn2 : ∑ i : Fin 3, n i ^ 2 = 1) (z : ValueVec) :
    ‖M n z‖ ≤ 3 * ‖z‖ := by
  have h3 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using hn2
  have e0 : ∑ k : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) k ^ 2 ≤ 1 := by
    simp [Fin.sum_univ_three]
  have hu : ∑ k : Fin 3, KWClifford039.uSeed n k ^ 2 ≤ 1 := by
    have h : ∑ k : Fin 3, KWClifford039.uSeed n k ^ 2 = n 0 ^ 2 + n 1 ^ 2 := by
      simp [KWClifford039.uSeed, Fin.sum_univ_three]
    rw [h]; nlinarith [sq_nonneg (n 2)]
  have hv : ∑ k : Fin 3, KWClifford039.vSeed n k ^ 2 ≤ 1 := by
    have h : ∑ k : Fin 3, KWClifford039.vSeed n k ^ 2 = n 1 ^ 2 + n 0 ^ 2 := by
      simp [KWClifford039.vSeed, Fin.sum_univ_three]
    rw [h]; nlinarith [sq_nonneg (n 2)]
  have t1 := norm_N_lie_le KWClifford039.formAct_N0_sq e0 z
  have t2 := norm_N_lie_le KWClifford039.formAct_N1_sq hu z
  have t3 := norm_N_lie_le KWClifford039.formAct_N2_sq hv z
  rw [KWClifford039.M_compact n z]
  linarith [norm_add_le (formAct (N 0) (lieAct ![1, 0, 0] z)
      + formAct (N 1) (lieAct (KWClifford039.uSeed n) z))
      (formAct (N 2) (lieAct (KWClifford039.vSeed n) z)),
    norm_add_le (formAct (N 0) (lieAct ![1, 0, 0] z))
      (formAct (N 1) (lieAct (KWClifford039.uSeed n) z)), t1, t2, t3]

/-! ## 4. The affine tangential coefficients -/

/-- `|δ_{jk} - n_j n_k| ≤ 1` for unit `n`. -/
theorem coeff_abs_le {n : E3} (hn2 : ∑ i : Fin 3, n i ^ 2 = 1) (j k : Fin 3) :
    |(if j = k then (1 : ℝ) else 0) - n j * n k| ≤ 1 := by
  have hsq : ∀ i : Fin 3, n i ^ 2 ≤ 1 := by
    intro i
    have h := Finset.single_le_sum (f := fun m : Fin 3 => n m ^ 2)
      (fun m _ => sq_nonneg (n m)) (Finset.mem_univ i)
    rw [hn2] at h
    exact h
  have hj := hsq j
  have hk := hsq k
  rw [abs_le]
  by_cases h : j = k
  · have hjk : (if j = k then (1 : ℝ) else 0) - n j * n k = 1 - n j ^ 2 := by
      rw [if_pos h, ← h]; ring
    rw [hjk]
    constructor <;> nlinarith [hj, sq_nonneg (n j)]
  · have hjk : (if j = k then (1 : ℝ) else 0) - n j * n k = -(n j * n k) := by
      rw [if_neg h]; ring
    rw [hjk]
    constructor <;> nlinarith [hj, hk, sq_nonneg (n j - n k), sq_nonneg (n j + n k)]

/-- **`‖dM j n z‖ ≤ 4 ‖z‖` for unit `n`.** -/
theorem norm_dM_le {n : E3} (hn2 : ∑ i : Fin 3, n i ^ 2 = 1) (j : Fin 3) (z : ValueVec) :
    ‖dM j n z‖ ≤ 4 * ‖z‖ := by
  have hd : dM j n z
      = ((if j = 0 then (1 : ℝ) else 0) - n j * n 0) • M0 z
        + ((if j = 1 then (1 : ℝ) else 0) - n j * n 1) • M1 z := rfl
  have c0 := coeff_abs_le hn2 j 0
  have c1 := coeff_abs_le hn2 j 1
  have hs0 : ‖((if j = 0 then (1 : ℝ) else 0) - n j * n 0) • M0 z‖
      = |(if j = 0 then (1 : ℝ) else 0) - n j * n 0| * ‖M0 z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have hs1 : ‖((if j = 1 then (1 : ℝ) else 0) - n j * n 1) • M1 z‖
      = |(if j = 1 then (1 : ℝ) else 0) - n j * n 1| * ‖M1 z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have m0 := norm_M0_le z
  have m1 := norm_M1_le z
  have b0 : |(if j = 0 then (1 : ℝ) else 0) - n j * n 0| * ‖M0 z‖ ≤ 1 * (2 * ‖z‖) :=
    mul_le_mul c0 m0 (norm_nonneg _) zero_le_one
  have b1 : |(if j = 1 then (1 : ℝ) else 0) - n j * n 1| * ‖M1 z‖ ≤ 1 * (2 * ‖z‖) :=
    mul_le_mul c1 m1 (norm_nonneg _) zero_le_one
  rw [hd]
  linarith [norm_add_le (((if j = 0 then (1 : ℝ) else 0) - n j * n 0) • M0 z)
    (((if j = 1 then (1 : ℝ) else 0) - n j * n 1) • M1 z), hs0, hs1, b0, b1]

/-! ## 5. The full bound -/

/-- **`‖C n z‖ ≤ 18 ‖z‖`, universal in the unit direction `n` and the fiber vector `z`.** -/
theorem cBound041 : ∀ n : E3, ‖n‖ = 1 → ∀ z : ValueVec,
    ‖KWSingular035.C n z‖ ≤ 18 * ‖z‖ := by
  intro n hn z
  have hn2 : ∑ i : Fin 3, n i ^ 2 = 1 := by
    have h : ‖n‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hK : ‖∑ j : Fin 3, formAct (K j) (dM j n z)‖ ≤ 12 * ‖z‖ := by
    rw [Fin.sum_univ_three]
    have e0 : ‖formAct (K 0) (dM 0 n z)‖ = ‖dM 0 n z‖ := norm_formAct_K 0 _
    have e1 : ‖formAct (K 1) (dM 1 n z)‖ = ‖dM 1 n z‖ := norm_formAct_K 1 _
    have e2 : ‖formAct (K 2) (dM 2 n z)‖ = ‖dM 2 n z‖ := norm_formAct_K 2 _
    linarith [norm_add_le (formAct (K 0) (dM 0 n z) + formAct (K 1) (dM 1 n z))
        (formAct (K 2) (dM 2 n z)),
      norm_add_le (formAct (K 0) (dM 0 n z)) (formAct (K 1) (dM 1 n z)),
      e0, e1, e2, norm_dM_le hn2 0 z, norm_dM_le hn2 1 z, norm_dM_le hn2 2 z]
  have hg : ‖(2 : ℝ) • gammaFiber n (M n z)‖ = 2 * ‖M n z‖ := by
    rw [norm_smul, gammaFiber_norm n hn2]
    norm_num
  rw [C_def n z]
  linarith [norm_sub_le (∑ j : Fin 3, formAct (K j) (dM j n z))
      ((2 : ℝ) • gammaFiber n (M n z)),
    hK, hg, norm_M_le hn2 z]

end KWCBound041

#print axioms KWCBound041.cBound041

/-
Packet 034, helper A: constant-fiber algebra for the principal angular-energy estimate.

Pure algebra on the frozen Clifford tables and the fiber action `formAct`:
* `L_diag`               : `L j j = -id`;
* `L_antisymm`           : `L k j = -L j k` for `j ≠ k`;
* `norm_formAct_K`       : `K_j` is a fiber isometry, and its corollary `norm_L`;
* `tangential_norm_expand` : the tangential square expanded as diagonal minus off-diagonal;
* `pointwise_young`      : the sqrt-free Young bound with constants `1/2` and `9/2`,
  together with `sphere_coord_sq`.

No new mathematics beyond the accepted suppliers; everything is derived from
`K_anticomm`, `formAct_formAct`, `formAct_diag`, `formAct_negMatrix` and `inner_formAct_K`.
-/
import PrincipalInterface

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPrincipal034A

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B
open KWPrincipal034
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The diagonal composite is minus the identity -/

theorem L_diag (j : Fin 3) (x : ValueVec) : L j j x = -x := by
  have hcomp : L j j x = formAct (fun a b => ∑ l : Fin 8, K j a l * K j l b) x :=
    formAct_formAct (K j) (K j) x
  have hmat : (fun a b : Fin 8 => ∑ l : Fin 8, K j a l * K j l b)
      = fun a b : Fin 8 => if a = b then (-1 : ℝ) else 0 := by
    funext a b
    have h := K_anticomm j j a b
    have hg : (if j = j then (if a = b then (-2 : ℝ) else 0) else 0)
        = (if a = b then (-2 : ℝ) else 0) := if_pos rfl
    rw [hg] at h
    by_cases hab : a = b
    · rw [if_pos hab] at h ⊢
      linarith
    · rw [if_neg hab] at h ⊢
      linarith
  rw [hcomp, hmat, formAct_diag, neg_one_smul]

/-! ## 2. Off-diagonal antisymmetry -/

theorem L_antisymm {j k : Fin 3} (h : j ≠ k) (x : ValueVec) : L k j x = - L j k x := by
  have hkj : L k j x = formAct (fun a b => ∑ l : Fin 8, K k a l * K j l b) x :=
    formAct_formAct (K k) (K j) x
  have hjk : L j k x = formAct (fun a b => ∑ l : Fin 8, K j a l * K k l b) x :=
    formAct_formAct (K j) (K k) x
  have hmat : (fun a b : Fin 8 => ∑ l : Fin 8, K k a l * K j l b)
      = fun a b : Fin 8 => -(∑ l : Fin 8, K j a l * K k l b) := by
    funext a b
    have hh := K_anticomm k j a b
    rw [if_neg (Ne.symm h)] at hh
    linarith
  rw [hkj, hjk, hmat, formAct_negMatrix]

/-! ## 3. Fiber isometry -/

theorem norm_formAct_K (j : Fin 3) (x : ValueVec) : ‖formAct (K j) x‖ = ‖x‖ := by
  have hLd : formAct (K j) (formAct (K j) x) = L j j x := rfl
  have hinner : ⟪formAct (K j) x, formAct (K j) x⟫_ℝ = ⟪x, x⟫_ℝ := by
    rw [inner_formAct_K, hLd, L_diag, inner_neg_right, neg_neg]
  have hsq : ‖formAct (K j) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
  nlinarith [hsq, norm_nonneg (formAct (K j) x), norm_nonneg x,
    sq_nonneg (‖formAct (K j) x‖ - ‖x‖), sq_nonneg (‖formAct (K j) x‖ + ‖x‖)]

theorem norm_L (j k : Fin 3) (x : ValueVec) : ‖L j k x‖ = ‖x‖ := by
  have hL : L j k x = formAct (K j) (formAct (K k) x) := rfl
  rw [hL, norm_formAct_K, norm_formAct_K]

/-! ## 4. Expansion of the tangential square -/

theorem tangential_norm_expand (w : Fin 3 → ValueVec) :
    ‖∑ j : Fin 3, formAct (K j) (w j)‖ ^ 2
      = (∑ j : Fin 3, ‖w j‖ ^ 2) - ∑ j : Fin 3, ∑ k : Fin 3,
          (if j = k then 0 else ⟪w j, L j k (w k)⟫_ℝ) := by
  have hterm : ∀ j k : Fin 3, ⟪formAct (K j) (w j), formAct (K k) (w k)⟫_ℝ
      = -⟪w j, L j k (w k)⟫_ℝ := by
    intro j k
    have hL : L j k (w k) = formAct (K j) (formAct (K k) (w k)) := rfl
    rw [hL, inner_formAct_K]
  have hexp : ‖∑ j : Fin 3, formAct (K j) (w j)‖ ^ 2
      = ∑ j : Fin 3, ∑ k : Fin 3, ⟪formAct (K j) (w j), formAct (K k) (w k)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun j _ => inner_sum _ _ _
  have hdiag : ∀ j : Fin 3, ⟪formAct (K j) (w j), formAct (K j) (w j)⟫_ℝ
      = ‖w j‖ ^ 2 - (if j = j then 0 else ⟪w j, L j j (w j)⟫_ℝ) := by
    intro j
    rw [if_pos rfl, sub_zero, hterm j j, L_diag, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq]
  have hoff : ∀ j k : Fin 3, j ≠ k → ⟪formAct (K j) (w j), formAct (K k) (w k)⟫_ℝ
      = -(if j = k then 0 else ⟪w j, L j k (w k)⟫_ℝ) := by
    intro j k hjk
    rw [if_neg hjk, hterm j k]
  rw [hexp]
  simp only [Fin.sum_univ_three]
  rw [hdiag 0, hdiag 1, hdiag 2,
    hoff 0 1 (by decide), hoff 0 2 (by decide),
    hoff 1 0 (by decide), hoff 1 2 (by decide),
    hoff 2 0 (by decide), hoff 2 1 (by decide)]
  ring

/-! ## 5. The sqrt-free pointwise Young bound -/

theorem sphere_coord_sq (u : sphere (0 : E3) 1) : ∑ j : Fin 3, (u : E3) j ^ 2 = 1 := by
  have hnorm : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hsq : ‖(u : E3)‖ ^ 2 = 1 := by rw [hnorm]; norm_num
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

theorem pointwise_young (n : E3) (hn : ∑ j : Fin 3, n j ^ 2 = 1) (x : ValueVec)
    (y : Fin 3 → ValueVec) :
    |∑ j : Fin 3, ∑ k : Fin 3, (if j = k then 0 else n j * ⟪x, L j k (y k)⟫_ℝ)|
      ≤ (1/2 : ℝ) * (∑ k : Fin 3, ‖y k‖ ^ 2) + (9/2 : ℝ) * ‖x‖ ^ 2 := by
  have hpair : ∀ j k : Fin 3, |n j * ⟪x, L j k (y k)⟫_ℝ|
      ≤ ‖y k‖ ^ 2 / 4 + n j ^ 2 * ‖x‖ ^ 2 := by
    intro j k
    have hcs : |⟪x, L j k (y k)⟫_ℝ| ≤ ‖x‖ * ‖y k‖ := by
      have h := abs_real_inner_le_norm x (L j k (y k))
      rwa [norm_L] at h
    have h6 : |n j| * |⟪x, L j k (y k)⟫_ℝ| ≤ |n j| * (‖x‖ * ‖y k‖) :=
      mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    have h7 : |n j| * (‖x‖ * ‖y k‖) ≤ ‖y k‖ ^ 2 / 4 + n j ^ 2 * ‖x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖y k‖ / 2 - |n j| * ‖x‖), sq_abs (n j)]
    calc |n j * ⟪x, L j k (y k)⟫_ℝ| = |n j| * |⟪x, L j k (y k)⟫_ℝ| := abs_mul _ _
      _ ≤ |n j| * (‖x‖ * ‖y k‖) := h6
      _ ≤ ‖y k‖ ^ 2 / 4 + n j ^ 2 * ‖x‖ ^ 2 := h7
  have habs : |∑ j : Fin 3, ∑ k : Fin 3, (if j = k then 0 else n j * ⟪x, L j k (y k)⟫_ℝ)|
      ≤ ∑ j : Fin 3, ∑ k : Fin 3, |(if j = k then 0 else n j * ⟪x, L j k (y k)⟫_ℝ)| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
  have hbound : ∀ j k : Fin 3, |(if j = k then 0 else n j * ⟪x, L j k (y k)⟫_ℝ)|
      ≤ (if j = k then 0 else ‖y k‖ ^ 2 / 4 + n j ^ 2 * ‖x‖ ^ 2) := by
    intro j k
    by_cases h : j = k
    · rw [if_pos h, if_pos h, abs_zero]
    · rw [if_neg h, if_neg h]
      exact hpair j k
  have hstep : ∑ j : Fin 3, ∑ k : Fin 3, |(if j = k then 0 else n j * ⟪x, L j k (y k)⟫_ℝ)|
      ≤ ∑ j : Fin 3, ∑ k : Fin 3, (if j = k then 0 else ‖y k‖ ^ 2 / 4 + n j ^ 2 * ‖x‖ ^ 2) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hbound j k
  have hfin : ∑ j : Fin 3, ∑ k : Fin 3, (if j = k then 0 else ‖y k‖ ^ 2 / 4 + n j ^ 2 * ‖x‖ ^ 2)
      ≤ (1/2 : ℝ) * (∑ k : Fin 3, ‖y k‖ ^ 2) + (9/2 : ℝ) * ‖x‖ ^ 2 := by
    simp only [Fin.sum_univ_three] at hn ⊢
    rw [if_pos trivial, if_pos trivial, if_pos trivial,
      if_neg (by decide : ¬((0 : Fin 3) = 1)), if_neg (by decide : ¬((0 : Fin 3) = 2)),
      if_neg (by decide : ¬((1 : Fin 3) = 0)), if_neg (by decide : ¬((1 : Fin 3) = 2)),
      if_neg (by decide : ¬((2 : Fin 3) = 0)), if_neg (by decide : ¬((2 : Fin 3) = 1))]
    have hx : (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * ‖x‖ ^ 2 = ‖x‖ ^ 2 := by rw [hn]; ring
    nlinarith [sq_nonneg ‖x‖, hx]
  exact le_trans habs (le_trans hstep hfin)

/-! ## Axiom audit -/

#print axioms KWPrincipal034A.L_diag
#print axioms KWPrincipal034A.L_antisymm
#print axioms KWPrincipal034A.norm_formAct_K
#print axioms KWPrincipal034A.norm_L
#print axioms KWPrincipal034A.tangential_norm_expand
#print axioms KWPrincipal034A.sphere_coord_sq
#print axioms KWPrincipal034A.pointwise_young

end KWPrincipal034A

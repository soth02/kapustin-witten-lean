import KerRealAbstractCliffordPrincipalProduct1180
import KerRealAbstractCliffordKernelDomination1180
/-! # R1 leaf L6: the cutoff source for the abstract Clifford operator (job kerreal-r1cutoff6-1184-526905)

Transcription of the accepted 935 proof of `KerRealSuppliedCutoffSource935.supplied_cutoff_source`
(src/KerRealSuppliedCutoffSource935.lean:141-196) to the abstract carriers `EuclideanSpace ℝ (Fin n)` /
`EuclideanSpace ℝ (Fin m)` and an arbitrary coefficient family `α` with the LEFT Clifford relation:
* `principal_product` ↦ accepted L4 `principalA_localized_product1180` (1180);
* 924 `symbol_norm` (an equality at the 4×4 table) ↦ accepted L2 child `symbolA_opNorm_le1180` (an inequality);
* `principal_smooth`, `principal_zero_near`, `localized_smooth`, `source_support` (stated at n = 4) are re-proved
  below at every n, m from the accepted 6a facts `contDiff_dvecN`, `dvecN_of_line` and 935 `ball_open`,
  `ball_subset` (same proof text, `E ↦ En n`, `dvec ↦ dvecN`).
This module does not import the sorry-bearing 1175 skeleton. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff Topology BigOperators

namespace KerRealAbstractCliffordCutoffSource1184

abbrev Z := KerRealE1SymbolBridge924.Z
abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)
open KerRealAbstractCliffordAlgebra1178 (CliffordRel symbolA kernelA)
open KerRealAbstractCliffordDerivative1178 (dvecN principalA laplacianN localizedA sourceA)

/-- 935 `localized_smooth` at every `n`. -/
theorem localizedA_smooth1184 {n : ℕ} (R : ℝ) (hR : R = 1 ∨ R = (3/4 : ℝ))
    (chi : Z → ℝ) (F : Z → En n) (hc : ContDiff ℝ ∞ chi)
    (hs : tsupport chi ⊆ KerRealSuppliedCutoffSource935.ball R)
    (hF : ContDiffOn ℝ ∞ F (KerRealSuppliedCutoffSource935.ball 1)) :
    ContDiff ℝ ∞ (localizedA chi F) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport chi
  · exact hc.contDiffAt.smul (hF.contDiffAt ((KerRealSuppliedCutoffSource935.ball_open 1).mem_nhds
      (KerRealSuppliedCutoffSource935.ball_subset R hR (hs hz))))
  · apply (contDiffAt_const (c := (0 : En n))).congr_of_eventuallyEq
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hz] with q hq
    simp only [localizedA, hq, Pi.zero_apply, zero_smul]

/-- 935 `principal_smooth` at every `n, m` and every `α` (from 6a `contDiff_dvecN`). -/
theorem principalA_smooth1184 {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m)) (G : Z → En n)
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (principalA α G) := by
  have he : principalA α G = fun z => ∑ j : Fin 3, α j (dvecN G z j) := rfl
  rw [he]
  apply ContDiff.sum
  intro j _
  exact (α j).contDiff.comp (KerRealAbstractCliffordDerivative1178.contDiff_dvecN hG j)

/-- 935 `principal_zero_near` at every `n, m` and every `α`. -/
theorem principalA_zero_near1184 {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m)) (G : Z → En n) (z : Z)
    (hz : G =ᶠ[𝓝 z] 0) : principalA α G z = 0 := by
  have hd (j : Fin 3) : dvecN G z j = 0 := by
    apply KerRealAbstractCliffordDerivative1178.dvecN_of_line
    apply (hasDerivAt_const (z j) (0 : En n)).congr_of_eventuallyEq
    have ht : ContinuousAt (Function.update z j) (z j) :=
      (hasDerivAt_update z j (z j)).continuousAt
    have ht' : Filter.Tendsto (Function.update z j) (𝓝 (z j)) (𝓝 z) := by
      simpa only [Function.update_eq_self] using ht.tendsto
    have he := hz.comp_tendsto ht'
    exact he
  simp only [principalA, hd, map_zero, Finset.sum_const_zero]

/-- 935 `source_support` at every `n, m` and every `α`. -/
theorem sourceA_support1184 {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m)) (chi : Z → ℝ) (F : Z → En n) :
    tsupport (sourceA α chi F) ⊆ tsupport chi := by
  classical
  apply closure_minimal _ (isClosed_tsupport chi)
  intro z hz
  by_contra hn
  have he : localizedA chi F =ᶠ[𝓝 z] 0 := by
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hn] with q hq
    simp only [localizedA, hq, Pi.zero_apply, zero_smul]
  exact hz (principalA_zero_near1184 α (localizedA chi F) z he)

variable {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m))

/-- R1 leaf L6 (1175 skeleton `supplied_cutoff_source`, KerRealR1AbstractClifford1175.lean:149-174, same
binders and conclusion). -/
theorem suppliedCutoffSourceA1184 (hα : CliffordRel α)
    (R : ℝ) (hR : R = 1 ∨ R = (3/4 : ℝ))
    (chi : Z → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hchi : ContDiff ℝ ∞ chi) (hcompact : HasCompactSupport chi)
    (hrange : ∀ z : Z, 0 ≤ chi z ∧ chi z ≤ 1)
    (hsupport : tsupport chi ⊆ KerRealSuppliedCutoffSource935.ball R)
    (hgradient : ∀ z : Z,
      Real.sqrt (∑ j : Fin 3, (KerRealE1SymbolBridge924.coordDeriv chi z j)^2) ≤ M)
    (F : Z → En n) (V : Z → (En n →L[ℝ] En m)) (K : ℝ) (hK : 0 ≤ K)
    (hF : ContDiffOn ℝ ∞ F (KerRealSuppliedCutoffSource935.ball 1))
    (hV : AEStronglyMeasurable V (volume.restrict (KerRealSuppliedCutoffSource935.ball 1)))
    (hF2 : IntegrableOn (fun z => ‖F z‖^2) (KerRealSuppliedCutoffSource935.ball 1) volume)
    (hsystem : ∀ z ∈ KerRealSuppliedCutoffSource935.ball 1, ‖V z‖ ≤ K ∧
      principalA α F z + (V z) (F z) = 0) :
    ContDiff ℝ ∞ (localizedA chi F) ∧
    HasCompactSupport (localizedA chi F) ∧
    ContDiff ℝ ∞ (sourceA α chi F) ∧
    tsupport (sourceA α chi F) ⊆ tsupport chi ∧
    (∀ z ∈ KerRealSuppliedCutoffSource935.ball R,
      sourceA α chi F z =
        symbolA α (fun j => KerRealE1SymbolBridge924.coordDeriv chi z j) (F z) -
        chi z • (V z) (F z) ∧
      ‖sourceA α chi F z‖ ≤ (M + K) * ‖F z‖) ∧
    (∀ z : Z, z ∉ KerRealSuppliedCutoffSource935.ball R → sourceA α chi F z = 0) := by
  have hG := localizedA_smooth1184 R hR chi F hchi hsupport hF
  refine ⟨hG, ?_, principalA_smooth1184 α _ hG, sourceA_support1184 α chi F, ?_, ?_⟩
  · exact hcompact.smul_right
  · intro z hz
    have hz1 := KerRealSuppliedCutoffSource935.ball_subset R hR hz
    have hFz := hF.contDiffAt ((KerRealSuppliedCutoffSource935.ball_open 1).mem_nhds hz1)
    have he := KerRealAbstractCliffordPrincipalProduct1180.principalA_localized_product1180 α chi F z
      (hchi.differentiable (by simp)).differentiableAt
      (hFz.differentiableAt (by simp))
    have hs := (hsystem z hz1).2
    have hid : sourceA α chi F z =
        symbolA α (fun j => KerRealE1SymbolBridge924.coordDeriv chi z j) (F z) -
          chi z • (V z) (F z) := by
      change principalA α (localizedA chi F) z = _
      rw [he, eq_neg_of_add_eq_zero_left hs, smul_neg, sub_eq_add_neg]
    refine ⟨hid, ?_⟩
    rw [hid]
    calc
      _ ≤ ‖symbolA α (fun j => KerRealE1SymbolBridge924.coordDeriv chi z j) (F z)‖ +
            ‖chi z • (V z) (F z)‖ := norm_sub_le _ _
      _ ≤ M * ‖F z‖ + K * ‖F z‖ := by
        apply add_le_add
        · calc
            _ ≤ ‖symbolA α (fun j => KerRealE1SymbolBridge924.coordDeriv chi z j)‖ * ‖F z‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ Real.sqrt (∑ j : Fin 3, (KerRealE1SymbolBridge924.coordDeriv chi z j)^2) * ‖F z‖ :=
                mul_le_mul_of_nonneg_right
                  (KerRealAbstractCliffordKernelDomination1180.symbolA_opNorm_le1180 α hα _)
                  (norm_nonneg _)
            _ ≤ M * ‖F z‖ := mul_le_mul_of_nonneg_right (hgradient z) (norm_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hrange z).1]
          calc
            _ ≤ 1 * ‖(V z) (F z)‖ := mul_le_mul_of_nonneg_right (hrange z).2 (norm_nonneg _)
            _ ≤ K * ‖F z‖ := by
              rw [one_mul]
              exact ((V z).le_opNorm (F z)).trans
                (mul_le_mul_of_nonneg_right (hsystem z hz1).1 (norm_nonneg _))
      _ = _ := by ring
  · intro z hz
    have hn : z ∉ tsupport (sourceA α chi F) := fun hm =>
      hz (hsupport (sourceA_support1184 α chi F hm))
    exact (not_mem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds

end KerRealAbstractCliffordCutoffSource1184

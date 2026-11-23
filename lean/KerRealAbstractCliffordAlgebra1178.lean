import KerRealE1Clifford922
import KerRealE1SymbolBridge924
import KerRealPuncturedKernel933
import Mathlib.Analysis.InnerProductSpace.Adjoint
/-! # R1 Clifford algebra carrier, L1, L3, I1a (job kerreal-r1algebra-1178-73973a). Definitions re-homed verbatim from
work/parallel-kw/kerreal-r1scope-1175-8381f6/src/KerRealR1AbstractClifford1175.lean (En :29,
CliffordRel :32-36, symbolA :47-48, kernelA :51-52, alpha924 :90-91); `Z` spelled
`KerRealE1SymbolBridge924.Z`; three statements L1 (:98), L3 (:109), I1a (:236) proved from the LEFT relation only. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators RealInnerProductSpace

namespace KerRealAbstractCliffordAlgebra1178

abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- LEFT (Gram) Clifford relation, the only symbol hypothesis of R1. -/
def CliffordRel {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m)) : Prop :=
  ∀ i j : Fin 3,
    (ContinuousLinearMap.adjoint (α i)).comp (α j) +
        (ContinuousLinearMap.adjoint (α j)).comp (α i) =
      if i = j then (2 : ℝ) • ContinuousLinearMap.id ℝ (En n) else 0

/-- Symbol `σ_α(ξ) = ∑ ξ_j α_j`. -/
noncomputable def symbolA {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m)) (xi : Fin 3 → ℝ) :
    En n →L[ℝ] En m :=
  ∑ j : Fin 3, xi j • α j

/-- Fundamental-solution kernel `∑ κ_j(t) α_j*` (933 `kernel` at `alpha924`). -/
noncomputable def kernelA {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m))
    (t : KerRealE1SymbolBridge924.Z) : En m →L[ℝ] En n :=
  ∑ j : Fin 3, KerRealPuncturedKernel933.kappa t j • ContinuousLinearMap.adjoint (α j)

/-- The 924 symbol as an abstract `α` (n = m = 4). -/
noncomputable def alpha924 : Fin 3 → (En 4 →L[ℝ] En 4) :=
  fun j => (Matrix.toEuclideanLin (KerRealE1Clifford922.A j)).toContinuousLinearMap

/-! ## Pointwise consequences of the left relation (helpers, new names) -/

/-- The left relation applied to a vector. -/
theorem cliffordRel_apply_vec {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m)) (hα : CliffordRel α)
    (i j : Fin 3) (w : En n) :
    ContinuousLinearMap.adjoint (α i) (α j w) + ContinuousLinearMap.adjoint (α j) (α i w) =
      if i = j then (2 : ℝ) • w else 0 := by
  have h := DFunLike.congr_fun (hα i j) w
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] at h
  rw [h]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

/-- Gram form of the left relation: `⟪α_i v, α_j v⟫ = δ_ij ‖v‖²` (real symmetry of the inner product). -/
theorem cliffordRel_gram {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m)) (hα : CliffordRel α)
    (i j : Fin 3) (v : En n) :
    ⟪α i v, α j v⟫ = if i = j then ‖v‖ ^ 2 else 0 := by
  have h := congrArg (fun w => ⟪w, v⟫) (cliffordRel_apply_vec α hα i j v)
  simp only [inner_add_left, ContinuousLinearMap.adjoint_inner_left] at h
  rw [real_inner_comm (α i v) (α j v)] at h
  by_cases hij : i = j
  · rw [if_pos hij] at h ⊢
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    linarith
  · rw [if_neg hij] at h ⊢
    rw [inner_zero_left] at h
    linarith

/-- L1 (1175 :98): symbol norm identity from the left relation only. -/
theorem cliffordSymbol_norm_sq {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m)) (hα : CliffordRel α)
    (xi : Fin 3 → ℝ) (v : En n) :
    ‖symbolA α xi v‖ ^ 2 = (∑ j : Fin 3, (xi j) ^ 2) * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hv : symbolA α xi v = ∑ j : Fin 3, xi j • α j v := by
    simp only [symbolA, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  rw [hv, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, cliffordRel_gram α hα]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- L3 (1175 :109): Clifford contraction of a symmetric family. -/
theorem cliffordSymbol_contract {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m)) (hα : CliffordRel α)
    (H : Fin 3 → Fin 3 → En n) (hH : ∀ i j, H i j = H j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, ContinuousLinearMap.adjoint (α i) (α j (H i j))) =
      ∑ i : Fin 3, H i i := by
  set S := ∑ i : Fin 3, ∑ j : Fin 3, ContinuousLinearMap.adjoint (α i) (α j (H i j)) with hS
  have hswap : S = ∑ i : Fin 3, ∑ j : Fin 3, ContinuousLinearMap.adjoint (α j) (α i (H i j)) := by
    rw [hS, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [hH j i]))
  have h2 : S + S = (2 : ℝ) • ∑ i : Fin 3, H i i := by
    calc S + S = ∑ i : Fin 3, ∑ j : Fin 3, (ContinuousLinearMap.adjoint (α i) (α j (H i j)) +
            ContinuousLinearMap.adjoint (α j) (α i (H i j))) := by
          nth_rewrite 2 [hswap]
          rw [hS, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => by rw [← Finset.sum_add_distrib])
      _ = ∑ i : Fin 3, ∑ j : Fin 3, (if i = j then (2 : ℝ) • H i j else 0) := by
          simp only [cliffordRel_apply_vec α hα]
      _ = ∑ i : Fin 3, (2 : ℝ) • H i i := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      _ = (2 : ℝ) • ∑ i : Fin 3, H i i := by rw [Finset.smul_sum]
  rw [← two_smul ℝ S] at h2
  exact smul_right_injective (En n) (two_ne_zero : (2 : ℝ) ≠ 0) h2

/-- Adjoint of a `alpha924` entry is the transposed table (same Mathlib route as the 1175 adapter
`kernelA_alpha924`, re-proved here under a new name; no 1175 constant is used). -/
theorem adjoint_alpha924_eq (k : Fin 3) :
    ContinuousLinearMap.adjoint (alpha924 k) =
      (Matrix.toEuclideanLin ((KerRealE1Clifford922.A k).transpose)).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [alpha924]
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rfl

/-- I1a (1175 :236): the 924 table satisfies the left relation (from accepted 922 `clifford_left`). -/
theorem cliffordRel_alpha924 : CliffordRel alpha924 := by
  intro i j
  rw [adjoint_alpha924_eq i, adjoint_alpha924_eq j]
  have hL := KerRealE1Clifford922.clifford_left i j
  refine ContinuousLinearMap.ext fun v => ?_
  apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
  simp only [alpha924, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', WithLp.equiv_add, Matrix.piLp_equiv_toEuclideanLin,
    Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  rw [← Matrix.add_mulVec, hL]
  by_cases hij : i = j
  · simp [hij, Matrix.smul_mulVec_assoc]
  · simp [hij]

end KerRealAbstractCliffordAlgebra1178

import KerRealAbstractCliffordAlgebra1178
/-! # R1 L2: kernel domination under the LEFT Clifford relation (job kerreal-r1kerneldom-1180-fb45b6)

(L2) `kernelA_domination1180`: `‖kernelA α t w‖ ≤ truncatedMajorant t * ‖w‖` for `radius t < 2`, from the left
relation `CliffordRel α` alone, at every `n m`. This is the 1175 skeleton leaf `kernel_domination`
(KerRealR1AbstractClifford1175.lean:104) at the re-homed 1178 definitions.

CHANGED MECHANISM (1175 contract, card 3), an INEQUALITY:
1. `kernelA α t = adjoint (symbolA α (kappa t))` (the adjoint is conjugate-linear, and conjugation on `ℝ` is trivial);
2. `‖symbolA α ξ‖ ≤ √(∑ ξ_j²)` from L1 (`cliffordSymbol_norm_sq`) through `opNorm_le_bound`;
3. `‖adjoint S‖ = ‖S‖` (`ContinuousLinearMap.adjoint` is a `LinearIsometryEquiv`);
4. for `t ≠ 0`, 933 `kappa_sq_sum` gives `√(∑ κ_j²) = c0 / r²`, and `0 < r < 2` (933 `radius_pos`) makes this the
   majorant; at `t = 0` every `κ_j` is `0`, so both sides vanish.
Not used: 933 `kernel_action_norm` / `kernel_opNorm` (equalities from the RIGHT relation, false for `n < m`),
`KerRealE1Clifford922.clifford_right`, any 1175 constant. `A.` of TARGET.md is spelled out in full (port item P1). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators RealInnerProductSpace

namespace KerRealAbstractCliffordKernelDomination1180

/-- Step 1: the abstract kernel is the adjoint of the symbol at `κ(t)`. -/
theorem kernelA_eq_adjoint_symbolA1180 {n m : ℕ}
    (α : Fin 3 → (KerRealAbstractCliffordAlgebra1178.En n →L[ℝ] KerRealAbstractCliffordAlgebra1178.En m))
    (t : KerRealE1SymbolBridge924.Z) :
    KerRealAbstractCliffordAlgebra1178.kernelA α t =
      ContinuousLinearMap.adjoint
        (KerRealAbstractCliffordAlgebra1178.symbolA α (KerRealPuncturedKernel933.kappa t)) := by
  simp only [KerRealAbstractCliffordAlgebra1178.kernelA, KerRealAbstractCliffordAlgebra1178.symbolA, map_sum,
    LinearIsometryEquiv.map_smulₛₗ, RCLike.conj_to_real]

/-- Step 2: operator-norm bound of the symbol from L1 (the left relation only). -/
theorem symbolA_opNorm_le1180 {n m : ℕ}
    (α : Fin 3 → (KerRealAbstractCliffordAlgebra1178.En n →L[ℝ] KerRealAbstractCliffordAlgebra1178.En m))
    (hα : KerRealAbstractCliffordAlgebra1178.CliffordRel α) (xi : Fin 3 → ℝ) :
    ‖KerRealAbstractCliffordAlgebra1178.symbolA α xi‖ ≤ Real.sqrt (∑ j : Fin 3, (xi j) ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have h := KerRealAbstractCliffordAlgebra1178.cliffordSymbol_norm_sq α hα xi v
  have hS : 0 ≤ ∑ j : Fin 3, (xi j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (xi j))
  have he : ‖KerRealAbstractCliffordAlgebra1178.symbolA α xi v‖ =
      Real.sqrt (∑ j : Fin 3, (xi j) ^ 2) * ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (KerRealAbstractCliffordAlgebra1178.symbolA α xi v)), h,
      Real.sqrt_mul hS, Real.sqrt_sq (norm_nonneg v)]
  exact le_of_eq he

/-- Steps 3-4: operator-norm form of (L2). -/
theorem kernelA_opNorm_le1180 {n m : ℕ}
    (α : Fin 3 → (KerRealAbstractCliffordAlgebra1178.En n →L[ℝ] KerRealAbstractCliffordAlgebra1178.En m))
    (hα : KerRealAbstractCliffordAlgebra1178.CliffordRel α)
    (t : KerRealE1SymbolBridge924.Z) (ht : KerRealPuncturedKernel933.radius t < 2) :
    ‖KerRealAbstractCliffordAlgebra1178.kernelA α t‖ ≤ KerRealPuncturedKernel933.truncatedMajorant t := by
  by_cases hz : t = 0
  · subst hz
    have hk : KerRealAbstractCliffordAlgebra1178.kernelA α 0 = 0 := by
      simp [KerRealAbstractCliffordAlgebra1178.kernelA, KerRealPuncturedKernel933.kappa]
    rw [hk, norm_zero, KerRealPuncturedKernel933.truncatedMajorant_zero]
  · have hmaj : KerRealPuncturedKernel933.truncatedMajorant t =
        KerRealPuncturedKernel933.c0 / (KerRealPuncturedKernel933.radius t) ^ 2 := by
      rw [KerRealPuncturedKernel933.truncatedMajorant,
        if_pos ⟨KerRealPuncturedKernel933.radius_pos t hz, ht⟩]
    have hc : 0 ≤ KerRealPuncturedKernel933.c0 / (KerRealPuncturedKernel933.radius t) ^ 2 :=
      div_nonneg (le_of_lt KerRealPuncturedKernel933.c0_pos) (sq_nonneg _)
    rw [kernelA_eq_adjoint_symbolA1180, LinearIsometryEquiv.norm_map, hmaj]
    calc ‖KerRealAbstractCliffordAlgebra1178.symbolA α (KerRealPuncturedKernel933.kappa t)‖
        ≤ Real.sqrt (∑ j : Fin 3, (KerRealPuncturedKernel933.kappa t j) ^ 2) :=
          symbolA_opNorm_le1180 α hα _
      _ = KerRealPuncturedKernel933.c0 / (KerRealPuncturedKernel933.radius t) ^ 2 := by
          rw [KerRealPuncturedKernel933.kappa_sq_sum t hz, Real.sqrt_sq hc]

/-- (L2) TARGET.md: kernel domination by the 933 truncated majorant, left relation only, every `n m`. -/
theorem kernelA_domination1180 {n m : ℕ}
    (α : Fin 3 → (KerRealAbstractCliffordAlgebra1178.En n →L[ℝ] KerRealAbstractCliffordAlgebra1178.En m))
    (hα : KerRealAbstractCliffordAlgebra1178.CliffordRel α)
    (t : KerRealE1SymbolBridge924.Z) (ht : KerRealPuncturedKernel933.radius t < 2)
    (w : KerRealAbstractCliffordAlgebra1178.En m) :
    ‖KerRealAbstractCliffordAlgebra1178.kernelA α t w‖ ≤
      KerRealPuncturedKernel933.truncatedMajorant t * ‖w‖ :=
  le_trans ((KerRealAbstractCliffordAlgebra1178.kernelA α t).le_opNorm w)
    (mul_le_mul_of_nonneg_right (kernelA_opNorm_le1180 α hα t ht) (norm_nonneg w))

end KerRealAbstractCliffordKernelDomination1180

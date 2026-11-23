import KerRealAbstractCliffordIntegral1180
import KerRealAbstractCliffordAlgebra1178
/-! # R1 card L5a: integrability of the abstract kernel against `principalA` (job kerreal-r1kernelint5a-1184-526905)

Target: the 1175 skeleton leaf `kernel_integrable` (KerRealR1AbstractClifford1175.lean:120-126), on the accepted
definitions `KerRealAbstractCliffordAlgebra1178.{En, kernelA}` and `KerRealAbstractCliffordDerivative1178.{principalA,
dvecN}`, with `Z` spelled `KerRealE1SymbolBridge924.Z`. No `CliffordRel` hypothesis. This module does not import the
1175 skeleton.

Route (coordinate-free; 1175 contract D3 respected, no 952 `principal_apply_*` row): expand
`kernelA α (z - q) (principalA α G q) = ∑ j ∑ i κ(z - q)_j • ((α j)* ∘ α i) (∂_i G q)`; each
`q ↦ κ(z - q)_j • ∂_i G q` is integrable by 6b `integrable_of_coordsN1180` and `reflected_scalar_integrableN1180`;
the fixed square map `(α j)* ∘ α i` preserves integrability (`ContinuousLinearMap.integrable_comp`); finite sums close. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff BigOperators

namespace KerRealAbstractCliffordKernelIntegrable1184

open KerRealAbstractCliffordAlgebra1178 (En kernelA)
open KerRealAbstractCliffordDerivative1178 (principalA dvecN)

/-- First discriminator (b): pointwise expansion of the kernel applied to the principal part. -/
theorem kernelA_principalA_expand1184 {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m))
    (G : KerRealE1SymbolBridge924.Z → En n) (z q : KerRealE1SymbolBridge924.Z) :
    kernelA α (z - q) (principalA α G q) =
      ∑ j : Fin 3, ∑ i : Fin 3, KerRealPuncturedKernel933.kappa (z - q) j •
        ((ContinuousLinearMap.adjoint (α j)).comp (α i)) (dvecN G q i) := by
  simp only [kernelA, principalA, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    map_sum, Finset.smul_sum, ContinuousLinearMap.comp_apply]
  exact Finset.sum_comm

/-- `q ↦ κ(z - q)_j • ∂_i G q` is integrable (coordinates: 6b `reflected_scalar_integrableN1180`). -/
theorem kappa_smul_dvecN_integrable1184 {n : ℕ} (G : KerRealE1SymbolBridge924.Z → En n)
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (z : KerRealE1SymbolBridge924.Z) (i j : Fin 3) :
    Integrable (fun q : KerRealE1SymbolBridge924.Z =>
        KerRealPuncturedKernel933.kappa (z - q) j • dvecN G q i)
      (volume : Measure KerRealE1SymbolBridge924.Z) := by
  refine KerRealAbstractCliffordIntegral1180.integrable_of_coordsN1180 _ (fun b => ?_)
  have h := KerRealAbstractCliffordIntegral1180.reflected_scalar_integrableN1180 G hG hGc z j i b
  have he : (fun q : KerRealE1SymbolBridge924.Z =>
        (KerRealPuncturedKernel933.kappa (z - q) j • dvecN G q i) b) =
      (fun q : KerRealE1SymbolBridge924.Z => KerRealPuncturedKernel933.kappa (z - q) j *
        KerRealE1SymbolBridge924.coordDeriv (fun p => G p b) q i) := by
    funext q
    rw [PiLp.smul_apply, smul_eq_mul]
    rfl
  rw [← he] at h
  exact h

/-- One `(i, j)` term: the fixed square map `(α j)* ∘ α i` applied to an integrable field. -/
theorem kernel_term_integrable1184 {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m))
    (G : KerRealE1SymbolBridge924.Z → En n)
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (z : KerRealE1SymbolBridge924.Z) (i j : Fin 3) :
    Integrable (fun q : KerRealE1SymbolBridge924.Z => KerRealPuncturedKernel933.kappa (z - q) j •
        ((ContinuousLinearMap.adjoint (α j)).comp (α i)) (dvecN G q i))
      (volume : Measure KerRealE1SymbolBridge924.Z) := by
  have h := ((ContinuousLinearMap.adjoint (α j)).comp (α i)).integrable_comp
    (kappa_smul_dvecN_integrable1184 G hG hGc z i j)
  have he : (fun q : KerRealE1SymbolBridge924.Z =>
        ((ContinuousLinearMap.adjoint (α j)).comp (α i))
          (KerRealPuncturedKernel933.kappa (z - q) j • dvecN G q i)) =
      (fun q : KerRealE1SymbolBridge924.Z => KerRealPuncturedKernel933.kappa (z - q) j •
        ((ContinuousLinearMap.adjoint (α j)).comp (α i)) (dvecN G q i)) := by
    funext q
    exact ContinuousLinearMap.map_smul _ _ _
  rw [he] at h
  exact h

/-- **L5a** (1175 skeleton `kernel_integrable`, :120-126): for every `n m`, every `α` (no Clifford relation), every
smooth compactly supported `G` and every `z`, `q ↦ kernelA α (z - q) (principalA α G q)` is integrable. -/
theorem kernelA_principalA_integrable1184 {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m))
    (G : KerRealE1SymbolBridge924.Z → En n)
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (z : KerRealE1SymbolBridge924.Z) :
    Integrable (fun q : KerRealE1SymbolBridge924.Z => kernelA α (z - q) (principalA α G q))
      (volume : Measure KerRealE1SymbolBridge924.Z) := by
  have he : (fun q : KerRealE1SymbolBridge924.Z => kernelA α (z - q) (principalA α G q)) =
      (fun q : KerRealE1SymbolBridge924.Z => ∑ j : Fin 3, ∑ i : Fin 3,
        KerRealPuncturedKernel933.kappa (z - q) j •
          ((ContinuousLinearMap.adjoint (α j)).comp (α i)) (dvecN G q i)) :=
    funext (fun q => kernelA_principalA_expand1184 α G z q)
  rw [he]
  refine integrable_finset_sum _ (fun j _ => ?_)
  exact integrable_finset_sum _ (fun i _ => kernel_term_integrable1184 α G hG hGc z i j)

end KerRealAbstractCliffordKernelIntegrable1184

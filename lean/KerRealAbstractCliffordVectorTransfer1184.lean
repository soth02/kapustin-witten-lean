import KerRealAbstractCliffordIntegral1180
import KerRealAbstractCliffordAlgebra1178
/-! # R1 L5b: abstract Clifford vector derivative transfer (job kerreal-r1transfer5b-1184-526905)

Target: the 1175 skeleton leaf L5b (`KerRealR1AbstractClifford1175.lean:128-134`, `vector_transfer`), stated on the
accepted library definitions (`kernelA`, `CliffordRel` from KerRealAbstractCliffordAlgebra1178; `principalA`, `dvecN`,
`laplacianN` from KerRealAbstractCliffordDerivative1178). Route (the accepted 970 `vector_transfer` proof, abstracted):
expand `kernelA α t (principalA α G q)` into the double sum of the SQUARE maps `adjoint (α i) ∘L α j : En n →L En n`
applied to `κ_i(t) • ∂_j G`; pull them out of the integral (`integral_sum_sum_clmN1180`); transfer each pair
(`transfer_ijN1180`); contract with L3 (`cliffordSymbol_contract`) on the symmetric Hessian (`dvecN_comm`).
This module does not import the sorry-bearing 1175 skeleton. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff

namespace KerRealAbstractCliffordVectorTransfer1184

open KerRealAbstractCliffordAlgebra1178 (En CliffordRel kernelA)
open KerRealAbstractCliffordDerivative1178 (dvecN principalA laplacianN)

/-- Pointwise expansion: `kernelA α t (principalA α G q) = ∑ᵢ ∑ⱼ (α i* ∘ α j) (κᵢ(t) • ∂ⱼ G(q))`. -/
theorem kernelA_principalA_expand1184 {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m))
    (G : KerRealE1SymbolBridge924.Z → En n) (t q : KerRealE1SymbolBridge924.Z) :
    kernelA α t (principalA α G q) =
      ∑ i : Fin 3, ∑ j : Fin 3, ((ContinuousLinearMap.adjoint (α i)).comp (α j))
        (KerRealPuncturedKernel933.kappa t i • dvecN G q j) := by
  unfold KerRealAbstractCliffordAlgebra1178.kernelA KerRealAbstractCliffordDerivative1178.principalA
  rw [ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ContinuousLinearMap.smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [ContinuousLinearMap.comp_apply, map_smul]

/-- Pointwise L3 step: `s • Δ G(q) = ∑ᵢ ∑ⱼ (α i* ∘ α j) (s • ∂ᵢ ∂ⱼ G(q))` under the left Clifford relation. -/
theorem smul_laplacianN_expand1184 {n m : ℕ} {α : Fin 3 → (En n →L[ℝ] En m)} (halpha : CliffordRel α)
    (G : KerRealE1SymbolBridge924.Z → En n) (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (s : ℝ) (q : KerRealE1SymbolBridge924.Z) :
    s • laplacianN G q =
      ∑ i : Fin 3, ∑ j : Fin 3, ((ContinuousLinearMap.adjoint (α i)).comp (α j))
        (s • dvecN (fun p => dvecN G p j) q i) := by
  have h := KerRealAbstractCliffordAlgebra1178.cliffordSymbol_contract α halpha
    (fun i j => dvecN (fun p => dvecN G p j) q i)
    (fun i j => KerRealAbstractCliffordDerivative1178.dvecN_comm hG q i j)
  beta_reduce at h
  unfold KerRealAbstractCliffordDerivative1178.laplacianN
  rw [← h, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [ContinuousLinearMap.comp_apply, map_smul]

/-- R1 L5b (1175 skeleton `vector_transfer`, :128-134) on the accepted library definitions. -/
theorem kernelA_principalA_transfer1184 {n m : ℕ} {α : Fin 3 → (En n →L[ℝ] En m)}
    (halpha : CliffordRel α)
    (G : KerRealE1SymbolBridge924.Z → En n) (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (z : KerRealE1SymbolBridge924.Z) :
    (∫ q : KerRealE1SymbolBridge924.Z, kernelA α (z - q) (principalA α G q)
        ∂(volume : Measure KerRealE1SymbolBridge924.Z)) =
      -(∫ q : KerRealE1SymbolBridge924.Z, KerRealPuncturedKernel933.newtonian (z - q) • laplacianN G q
        ∂(volume : Measure KerRealE1SymbolBridge924.Z)) := by
  have e1 : (fun q : KerRealE1SymbolBridge924.Z => kernelA α (z - q) (principalA α G q)) =
      fun q : KerRealE1SymbolBridge924.Z => ∑ i : Fin 3, ∑ j : Fin 3,
        ((ContinuousLinearMap.adjoint (α i)).comp (α j))
          (KerRealPuncturedKernel933.kappa (z - q) i • dvecN G q j) :=
    funext (fun q => kernelA_principalA_expand1184 α G (z - q) q)
  have e2 : (fun q : KerRealE1SymbolBridge924.Z =>
      KerRealPuncturedKernel933.newtonian (z - q) • laplacianN G q) =
      fun q : KerRealE1SymbolBridge924.Z => ∑ i : Fin 3, ∑ j : Fin 3,
        ((ContinuousLinearMap.adjoint (α i)).comp (α j))
          (KerRealPuncturedKernel933.newtonian (z - q) • dvecN (fun p => dvecN G p j) q i) :=
    funext (fun q => smul_laplacianN_expand1184 halpha G hG _ q)
  rw [e1, e2,
    KerRealAbstractCliffordIntegral1180.integral_sum_sum_clmN1180
      (fun i j q => KerRealPuncturedKernel933.kappa (z - q) i • dvecN G q j)
      (fun i j => (KerRealAbstractCliffordIntegral1180.transfer_ijN1180 G hG hGc z i j).1)
      (fun i j => (ContinuousLinearMap.adjoint (α i)).comp (α j)),
    KerRealAbstractCliffordIntegral1180.integral_sum_sum_clmN1180
      (fun i j q => KerRealPuncturedKernel933.newtonian (z - q) • dvecN (fun p => dvecN G p j) q i)
      (fun i j => (KerRealAbstractCliffordIntegral1180.transfer_ijN1180 G hG hGc z i j).2.1)
      (fun i j => (ContinuousLinearMap.adjoint (α i)).comp (α j))]
  simp only [(KerRealAbstractCliffordIntegral1180.transfer_ijN1180 G hG hGc z _ _).2.2, map_neg,
    Finset.sum_neg_distrib]

end KerRealAbstractCliffordVectorTransfer1184

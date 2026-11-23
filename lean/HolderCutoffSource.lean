import HolderCutoffLocalization

/-! The cutoff source consists of the literal eight zero-background KW rows.
Its compactness is derived from actual derivatives, not imposed as a new premise. -/
set_option autoImplicit false
noncomputable section
namespace KWHolderCutoffSource
open KWTargetPerturbation KWA1Operator KWHolderCutoffLocalization KWKernelActualRows
open KWPrincipalSymbol KWA3SmoothCoreTools
open KWStaticKWDerivatives (coordDeriv)
open Set
open scoped ContDiff

theorem physical_linear_row_encoding (U : Correction) (p : Point) (r : Fin 8) (k : Fin 3) :
    physicalLinear 0 U p r k=principalTest (rowEncoding U) p r k := by
  have h := physical_linear_zero_principal (rowEncoding U) p r k
  simpa only [row_encoding_inverse] using h

theorem principal_source_smooth (U : Correction)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue U)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (physicalLinear 0 U) := by
  apply contDiff_pi.mpr
  intro r
  apply contDiff_pi.mpr
  intro k
  have he : (fun p => physicalLinear 0 U p r k)=fun p=>principalTest (rowEncoding U) p r k :=
    funext (fun p=>physical_linear_row_encoding U p r k)
  rw [he]
  exact ContDiff.sum (fun i _=>ContDiff.sum (fun c _=>contDiff_const.mul
    (KWA3CoreIBP.D_smooth (rowEncoding U c k) (row_encoding_smooth U hU c k) i)))

theorem principal_source_zero_outside (U : Correction)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue U)) (p : Point)
    (hp : p∉tsupport (correctionValue U)) : physicalLinear 0 U p=0 := by
  ext r k
  rw [physical_linear_row_encoding]
  change (∑i:Fin 4,∑c:Fin 8,symbol i r c*coordDeriv (rowEncoding U c k) p i)=0
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro c _
  have hn : p∉tsupport (rowEncoding U c k) := fun hc=>hp (row_encoding_support U c k hc)
  rw [coordDeriv_eq_fderiv_at _ p i ((row_encoding_smooth U hU c k).differentiable (by simp) p),
    fderiv_of_not_mem_tsupport ℝ hn]
  simp

theorem principal_source_support (U : Correction)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue U)) :
    tsupport (physicalLinear 0 U) ⊆ tsupport (correctionValue U) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra hn
  exact hp (principal_source_zero_outside U hU p hn)

theorem principal_source_compact (U : Correction)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue U))
    (hc : HasCompactSupport (correctionValue U)) : HasCompactSupport (physicalLinear 0 U) :=
  hc.of_isClosed_subset (isClosed_tsupport _) (principal_source_support U hU)

end KWHolderCutoffSource

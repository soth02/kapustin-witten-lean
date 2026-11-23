import MWLitLprimePhysicalLinearMap772
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# MWLitCpackElaboration1201 (MW P-M3, target MW-LIT-D23-INV-SP-L8-CPACK-ELABORATION-1201-Lean)

Elaborates the fixed fibre map `Cpack` of the 920 binder row
(work/parallel-kw/mwlit-offdiag-920-9f9575/CONTRACT.md:14) on the accepted 772 objects, using the
772 lifting template (MWLitLprimePhysicalLinearMap772.lean:42-57) with the TRANSPOSE
`(KWXprimeU0.M 3)ᵀ` (not `Mop 3`), and collapses `Jop` by the accepted `Jop_apply` (772:63).
Continuity comes from `LinearMap.toContinuousLinearMap` (finite-dimensional source `KWFmu370.St`).
-/

set_option autoImplicit false

namespace MWLitCpackElaboration1201

open scoped Matrix

/-- The 920 `Cpack` (CONTRACT.md:14), verbatim; only the name, the namespaces and the explicit
`(Rat.cast : ℚ → ℝ)` annotation are added. -/
noncomputable def Cpack1201 : KWFmu370.St →L[ℝ] KWFmu370.St :=
  LinearMap.toContinuousLinearMap
    (KWXprimeU0.flat.symm.toLinearMap ∘ₗ
      Matrix.toLin' ((KWXprimeU0.M 3)ᵀ.map (Rat.cast : ℚ → ℝ)) ∘ₗ
      KWXprimeU0.flat.toLinearMap ∘ₗ MWLitLprimePhysicalLinearMap772.Jop)

/-- Apply formula: `Jop = id` collapses and `toLin'` becomes `mulVec`. -/
theorem Cpack1201_apply (v : KWFmu370.St) :
    Cpack1201 v = KWXprimeU0.flat.symm
      (Matrix.mulVec ((KWXprimeU0.M 3)ᵀ.map (Rat.cast : ℚ → ℝ)) (KWXprimeU0.flat v)) := by
  rw [Cpack1201, LinearMap.coe_toContinuousLinearMap']
  simp only [LinearMap.comp_apply, MWLitLprimePhysicalLinearMap772.Jop_apply, LinearEquiv.coe_coe,
    Matrix.toLin'_apply]

/-- The underlying linear map, with `Jop` removed. -/
theorem Cpack1201_toLinearMap :
    (Cpack1201 : KWFmu370.St →ₗ[ℝ] KWFmu370.St) = KWXprimeU0.flat.symm.toLinearMap ∘ₗ
      Matrix.toLin' ((KWXprimeU0.M 3)ᵀ.map (Rat.cast : ℚ → ℝ)) ∘ₗ KWXprimeU0.flat.toLinearMap := by
  rw [Cpack1201, LinearMap.coe_toContinuousLinearMap]
  exact LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, MWLitLprimePhysicalLinearMap772.Jop_apply]

end MWLitCpackElaboration1201

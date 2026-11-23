import HolderCompactEstimate
import HolderCutoffBound

/-! The original local linear Holder predicate, proved with no analytic
supplier. The balls, all 24 components and exponent one third are unchanged. -/
set_option autoImplicit false
noncomputable section
namespace KWActualLinearHolder
open KWTargetPerturbation KWA3StaticCommutator KWA3LinearHolder
open KWHolderCutoffGeometry KWHolderCutoffLocalization KWHolderCutoffBound
open KWHolderCompactEstimate
open scoped ContDiff

theorem actual_classical_linear_holder : ClassicalLinearHolder := by
  obtain ⟨chi,hchi,hcompact,hsupport,hone⟩ := exists_cutoff
  obtain ⟨B,hB,hbound⟩ := localized_operator_bound chi hchi hcompact hsupport
  refine ⟨compactHolderConstant*B,mul_nonneg compact_holder_constant_positive.le hB,?_⟩
  intro U hU A F hA hF hval hsource x hx x' hx'
  have hG := localized_smooth_compact chi hchi hcompact hsupport U hU
  have hGs := (localized_support chi U).trans hsupport
  have hh := compact_field_difference (scalarMultiply chi U) hG.1 hG.2 hGs
    (B*(A+F)) (mul_nonneg hB (add_nonneg hA hF)) (hbound U hU A F hA hF hval hsource)
    x x' hx hx'
  rw [localized_recovery chi hone U hx,localized_recovery chi hone U hx'] at hh
  simpa only [dist_eq_norm,mul_assoc] using hh

end KWActualLinearHolder

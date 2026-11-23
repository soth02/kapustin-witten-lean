import ScalarBoundaryValidation

/-! Named, transparent interface for the externally supplied scalar background.
This specifies the six analytic inputs. It neither constructs a scalar nor
asserts an axiom supplying these inputs. The original MinimumKWTarget, whose
antecedent is the weaker ScalarData, is unchanged. Root separation is geometry
and remains a separate visible hypothesis of static validation. -/
noncomputable section
namespace KWTargetScalarImport
open KWTargetApproximation KWMinimumTarget
open KWTargetOrdinaryRates KWTargetKnotRates

/-- I0: the written scalar background package, not a proved existence result. -/
structure I0 (d : Data) : Prop where
  smooth : ScalarSmooth d
  equation : S1 d
  comparison : S2 d
  trace : S3 d
  ordinary : ∃ beta : ℝ, 1 < beta ∧ beta < 2 ∧ CompactScaledGradientBound d beta
  knots : KnotsEstimate d

theorem scalarData_of_I0 (d : Data) (h : I0 d) : ScalarData d :=
  ⟨h.smooth,h.equation,h.comparison,h.trace⟩

/-- Only I0 and positive root separation are consumed. This is the zero-bend
Good conclusion, with no uniqueness assertion or bent existence assertion. -/
theorem static_validation_from_I0 (d : Data) (epsilon C : ℝ)
    (ha : 0 < d.a) (h : I0 d) : Good d epsilon C 0 0 := by
  obtain ⟨beta,hbeta,_hbeta2,hordinary⟩ := h.ordinary
  exact KWTargetScalarValidation.static_validation_from_scalar_bounds d epsilon C beta
    ha h.smooth h.equation h.trace hbeta hordinary h.knots

end KWTargetScalarImport

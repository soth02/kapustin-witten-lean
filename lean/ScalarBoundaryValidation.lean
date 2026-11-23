import OrdinaryBoundaryRates
import KnotBoundaryRates

/-! Scalar-estimate form of static validation: every field boundary clause
is constructed from the displayed scalar estimates. The estimates are not
proved from the scalar PDE in this module. In particular this is neither
a scalar existence theorem nor a uniqueness or bent-KW theorem. -/
noncomputable section
namespace KWTargetScalarValidation
open KWTargetApproximation KWMinimumTarget
open KWTargetOrdinaryRates KWTargetKnotRates

/-- Exact consumed hypotheses: positive root separation; scalar smoothness
and scalar PDE; scalar ordinary value trace S3; beta>1; the compact ordinary
scaled-gradient estimate; and the full-hemisphere knot value/gradient estimate.
No O1/O2/K1/H1/E1 field predicate is a hypothesis. -/
theorem static_validation_from_scalar_bounds (d : Data) (epsilon C beta : ℝ)
    (ha : 0 < d.a) (hsmooth : ScalarSmooth d) (hpde : S1 d) (hS3 : S3 d)
    (hbeta : 1 < beta) (hordinary : CompactScaledGradientBound d beta)
    (hknot : KnotsEstimate d) : Good d epsilon C 0 0 := by
  obtain ⟨ho1,ho2⟩ := gradient_bound_implies_ordinary_boundary d beta hbeta hS3 hordinary
  exact static_validation d epsilon C hsmooth hpde ho1 ho2
    (estimate_implies_K1 d ha hknot)

end KWTargetScalarValidation

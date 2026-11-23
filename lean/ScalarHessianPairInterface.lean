import ScalarHessianTransportBound
import ScalarHessianTransportExtension

/-! Explicit intermediate interface for the remaining pair estimate. This
file does not assert that the interface holds. Its later consumer retains
the original actual derivatives and the original scalar Schauder statement. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarSchauderAssembly
open KWA3ScalarRescaleDefs Set Metric
open scoped ContDiff

def LocalScalarPairBound : Prop :=
  ∃C : ℝ,0≤C ∧ ∀f : Spatial→ℝ,
    ContDiff ℝ (∞ : WithTop ℕ∞) f →
    tsupport f⊆closedBall (0:Spatial) 2 →
    ∀g : Spatial→ℝ,Continuous g → ∀A F : ℝ,0≤A → 0≤F →
    (∀u∈closedBall (0:Spatial) 2,|f u|≤A) →
    (∀u v,|g u-g v|≤F*(dist u v)^(1/3:ℝ)) →
    (∀u∈ball (0:Spatial) (1/4),laplacian f u=g u) →
    ∀x∈ball (0:Spatial) (1/16),∀y∈ball (0:Spatial) (1/16),
      dist x y≤1/256 →
      ‖hessian f x-hessian f y‖≤C*(A+F)*(dist x y)^(1/3:ℝ)

end KWScalarSchauderAssembly

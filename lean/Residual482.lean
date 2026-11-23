import Gradient482
set_option autoImplicit false
noncomputable section
namespace KWIdent482
open KWCoordinateLaplacian KWNamed454 KWP7Ball459
noncomputable def LaplacianIdentification : Prop :=
  ∀ (f : Point → ℝ) (q : Point) (U : Set Point), IsOpen U → q ∈ U →
    ContDiffOn ℝ 2 f U → lap (f ∘ coords) (vec q) = laplacian f q
end KWIdent482
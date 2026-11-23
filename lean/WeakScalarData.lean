import A3WeakProduct

/-! Explicit compact weak scalar data on the original four-dimensional
coordinate space. This is an intermediate definition, not an asserted
regularity theorem. The actual half-space localization supplies it. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakScalar
open KWTargetPerturbation KWA3CoreIBP MeasureTheory Set
open scoped ContDiff

structure CompactWeakScalar (u : Point→ℝ) (du : Fin 4→Point→ℝ) (S : Set Point) : Prop where
  compact : IsCompact S
  value_integrable : Integrable u
  derivative_integrable : ∀i,Integrable (du i)
  value_support : Function.support u⊆S
  derivative_support : ∀i,Function.support (du i)⊆S
  test_identity : ∀phi : Point→ℝ,ContDiff ℝ (∞ : WithTop ℕ∞) phi →
    HasCompactSupport phi → ∀i : Fin 4,
      (∫p,u p*D phi i p)=-(∫p,du i p*phi p)

end KWWeakScalar

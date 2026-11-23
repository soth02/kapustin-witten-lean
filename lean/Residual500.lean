import Lap500
set_option autoImplicit false
noncomputable section
namespace KWTransport500
open KWP3493 KWP7Ball459 KWMinimumTarget KWTargetApproximation KWA3StaticSlices
open KWEnergyStepC3H2Model315.EP45Typed446
-- Exactly clause (b3), with no ball estimate, decay, or EP4F hidden in it.
noncomputable def NormTransport (d : Data) : Prop :=
  ∀ z : SpatialPoint, 0 < z 2 → ‖fderiv ℝ (diffE d) (center z)‖ = GF d z

theorem diffTransport_of (d : Data) (hS : ScalarSmooth d) (hN : NormTransport d) :
    DiffTransport d := ⟨diffE_C2 d hS, lap_transport d hS, hN⟩

theorem diffTransport_iff_norm (d : Data) (hS : ScalarSmooth d) :
    DiffTransport d ↔ NormTransport d :=
  ⟨fun h => h.2.2, diffTransport_of d hS⟩
end KWTransport500

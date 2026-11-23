import Norm506
set_option autoImplicit false
noncomputable section
namespace KWNorm506
open KWP3493 KWP7Ball459 KWTargetApproximation KWMinimumTarget KWA3StaticSlices
open KWEnergyStepC3H2Model315 KWEnergyStepC3H2Model315.EP45Typed446
open KWEnergyStepC3H2Model315.EP45S1464

theorem ep4f_of_P3_r3 (d : Data) (A Rs : ℝ) (ha : 0 < d.a)
    (hA : 0 ≤ A) (hRs : 4 * d.a ≤ Rs)
    (hS : ScalarSmooth d) (h1 : S1 d) (hDec : ScalarDecay d A Rs)
    (hP : KWP7Ball459.P7BallProp) : EP4F d A Rs :=
  KWTransport500.ep4f_of_P3_r2 d A Rs ha hA hRs hS h1 hDec hP (normTransport_of_smooth d hS)

theorem s8_of_P3_r3 (d : Data) (R0 C2 A Rs : ℝ) (hMW : MW43 C2)
    (ha : 0 < d.a) (hA : 0 ≤ A) (hRs : 4 * d.a ≤ Rs)
    (hS : ScalarSmooth d) (h1 : S1 d) (hDec : ScalarDecay d A Rs)
    (hP : KWP7Ball459.P7BallProp)
    (hR0 : EP6Typed432.r1s A Rs ≤ R0)
    (hEA1 : 4 * C2 * ((53 * A * Rs + 10 * d.a) / R0) ≤ 1) :
    KWEnergyStepC3S8Lean297.S8Concl d R0 (2 * C2) :=
  KWTransport500.s8_of_P3_r2 d R0 C2 A Rs hMW ha hA hRs hS h1 hDec hP
    (normTransport_of_smooth d hS) hR0 hEA1
end KWNorm506

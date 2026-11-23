import Main720
import Main699J
set_option autoImplicit false
namespace KWHBar720
open KWTargetApproximation KWMinimumTarget KWRootTailDecayHGrad289
open KWEnergyStepC3H2Model315.EP45S1464

theorem hgrad_consumer (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (hGT : KWHGradGT313.GT231) : HGRAD d :=
  KWHGrad651.hgrad_of_hBar d hd hs hGT (hbar d hd hs)

theorem tailDecay_consumer (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (hGT : KWHGradGT313.GT231) : KWRootL1fGap254.TailDecay d :=
  KWHGrad651.tailDecay_of_hBar d hd hs hGT (hbar d hd hs)

theorem decay_family_consumer : ∀ d : Data, ValidData d → ScalarData d →
    ∃ A Rs : ℝ, 0 ≤ A ∧ 4 * d.a ≤ Rs ∧ ScalarDecay d A Rs :=
  scalarDecay_family

theorem s8_consumer (hMW : ∃ C2 : ℝ, KWEnergyStepC3H2Model315.MW43 C2) :
    KWEnergyStepC3S8Lean297.S8 :=
  KWS8Repair699.s8_of_inherited_suppliers hMW scalarDecay_family
end KWHBar720

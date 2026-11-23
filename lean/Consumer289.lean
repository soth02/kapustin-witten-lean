import HGrad289

/-! Consumer seam for job kernel-root-taildecay-hgrad-lean-289: the `h093` binder of
`KWRootFrame281.L1f_ENDERR_frame281` (Frame281.lean:117; `L1f_ENDERR_on_data`, Bind259.lean:58-60)
instantiated from `HGRAD d`. `HGRAD d` is an extra hypothesis, not one of the binder's antecedents. -/

set_option autoImplicit false

noncomputable section

namespace KWRootTailDecayHGrad289Consumer
open KWRootTailDecayHGrad289

/-- The `h093` binder from `HGRAD d` (the `scalar_end_eta0` field is `ScalarEnd d` by `rfl`, 277 RP2). -/
theorem h093_of_hgrad (d : KWTargetApproximation.Data) {E : Type} (Q : KWRootJoin234.LeafPreds E)
    (hG : HGRAD d) :
    KWRootFrame281.FRAME281 d → (KWRootWTyping259.bindL1f d Q).scalar_end_eta0 →
      (KWRootWTyping259.bindL1f d Q).S1_scalar_eq →
      (KWRootWTyping259.bindL1f d Q).poisson_gradient → KWRootL1fGap254.TailDecay d :=
  fun hF hS _ _ => tailDecay_of_scalarEnd_hgrad d hS hF hG

end KWRootTailDecayHGrad289Consumer

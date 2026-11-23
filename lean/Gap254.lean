import Adapter247

/-! GAP object (job kernel-root-l1f-adapter-lean-254, outcome (ii)). The pinned ROOT closure has the
`(U, P)` background `KWTargetApproximation.staticBackground d` and its linearization
`KWA1Operator.staticLinear d`, but no `(u₂, z²)` model background, no `W = H − H₂`, and no
pinned bridge identifying the 086 frozen-reconstruction operator with `KWA1Operator.physicalLinear`.
This module only NAMES the missing objects as compiled definitions. Nothing is bound into
`LeafPreds` and nothing is claimed about them. `Pr2`/`Pi2` are `KWScalarCoordinateBridge.polyRe/polyIm` at the root list `[(0,0),(0,0)]`, the
same constructor as `Pr d = polyRe (roots d)`; that this list gives `z²` is not proved here. -/

set_option autoImplicit false

noncomputable section

namespace KWRootL1fGap254
open KWTargetApproximation

/-- `u₂` (ScalarEnd124.lean:26) on the point `(p 1, p 2, p 3) = (x, w, y)`. -/
noncomputable def u2pt (p : KWStaticKWDerivatives.Point) : ℝ := KWScalarEnd124.u2 (p 1) (p 2) (p 3)

/-- Model `Re P₂`: the `Pr` constructor at the double root `0`. -/
noncomputable def Pr2 : KWStaticKWDerivatives.Point → ℝ := KWScalarCoordinateBridge.polyRe [(0, 0), (0, 0)]

/-- Model `Im P₂`: the `Pi` constructor at the double root `0`. -/
noncomputable def Pi2 : KWStaticKWDerivatives.Point → ℝ := KWScalarCoordinateBridge.polyIm [(0, 0), (0, 0)]

/-- Missing object M1: the `(u₂, z²)` model background, by the same reconstruction maps as
`staticBackground d` (printed in build/Names254.out). -/
noncomputable def modelBackground : KWTargetPerturbation.Correction :=
  (KWStaticKWReconstruction.connection u2pt, KWStaticKWReconstruction.higgs u2pt Pr2 Pi2)

/-- Missing object M2: `W = H − H₂` as the difference of the two Lean linearizations. -/
noncomputable def W (d : Data) (v : KWTargetPerturbation.Correction) : KWAlignedAugmentedSource.Output :=
  KWA1Operator.staticLinear d v - KWA1Operator.physicalLinear modelBackground v

/-- Candidate carrier M3 (093 shape; NOT bound, NOT claimed): on `r > 2R₀`, `y‖W v‖ ≤ η(r)‖v(p)‖`
for every correction `v`, which says both that `W` is a fibre (zeroth-order) map and that its
fibre norm decays like `K (R₀/r + a²/r²)`. -/
noncomputable def TailDecay (d : Data) : Prop :=
  ∃ K R₀ : ℝ, 4 * d.a ≤ R₀ ∧ ∀ (v : KWTargetPerturbation.Correction) (p : KWTargetPerturbation.Point),
    0 < p 3 → 2 * R₀ < KWScalarEnd124.rad (p 1) (p 2) (p 3) →
      p 3 * ‖W d v p‖ ≤ K * (R₀ / KWScalarEnd124.rad (p 1) (p 2) (p 3)
        + d.a ^ 2 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2) * ‖(v.1 p, v.2 p)‖

end KWRootL1fGap254

#print KWScalarCoordinateBridge.polyRe
#check @KWTargetApproximation.roots
#print KWTargetApproximation.roots
#print KWComplexRootPotential.polynomial
#print axioms KWRootL1fGap254.modelBackground
#print axioms KWRootL1fGap254.W
#print axioms KWRootL1fGap254.TailDecay
#print axioms KWRootL1fGap254.u2pt
#print axioms KWRootL1fGap254.Pr2
#print axioms KWRootL1fGap254.Pi2

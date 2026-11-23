import Leaves659
set_option autoImplicit false
noncomputable section
namespace KWHBarL1b680
open KWCoordinateLaplacian KWTargetApproximation KWScalarEnd124

noncomputable def rho2 (p : Point) : ℝ := p.1 ^ 2 + p.2.1 ^ 2
noncomputable def f (p : Point) : ℝ := p.2.2 * (rho2 p + 4 * p.2.2 ^ 2 / 3)
noncomputable def g (a C : ℝ) (p : Point) : ℝ :=
  C / rad p.1 p.2.1 p.2.2 - 3 * a ^ 2 / rad p.1 p.2.1 p.2.2 ^ 2
noncomputable def q (d : Data) (p : Point) : ℝ :=
  KWPhysicalJetGeometry.planarPotential (roots d) p.1 p.2.1

-- 648 PROOF Step 2 (4), Step 3 (5). No derivative identity is asserted here.
def PlusSign : Prop := ∀ (d : Data) (C : ℝ), 0 < d.a → 4 * d.a ≤ C →
  ∀ p : Point, 0 < p.2.2 → 4 * d.a ≤ rad p.1 p.2.1 p.2.2 →
  -6 * d.a ^ 2 / rad p.1 p.2.1 p.2.2 ^ 4 +
    (q d p * Real.exp (-2 * g d.a C p) - rho2 p ^ 2) / f p ^ 2 ≤ 0

def MinusSign : Prop := ∀ (d : Data) (C : ℝ), 0 < d.a → 4 * d.a ≤ C →
  ∀ p : Point, 0 < p.2.2 → 4 * d.a ≤ rad p.1 p.2.1 p.2.2 →
  0 ≤ 6 * d.a ^ 2 / rad p.1 p.2.1 p.2.2 ^ 4 +
    (q d p * Real.exp (2 * g d.a C p) - rho2 p ^ 2) / f p ^ 2
end KWHBarL1b680

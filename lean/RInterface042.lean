/-
Packet 042, part 9 (frozen interface): the *regular remainder* `R042` of the actual angular
operator, and the literal split of `KWAngularOperator.potentialTerm` into the accepted singular
block `KWSingular035.M` and `R042`.

`potentialTerm n x y` is, by its frozen definition,

    (∑ j, K_j ad(A_j(n)) x) + (∑ i, N_i ad(Φ_i^reg(n)) x) + (∑ i, N_i ad(Φ_i^sing(n)) (hardy y)),

whose last summand is exactly `KWSingular035.M n (hardyPart y)`.  `R042 n x` is defined here as the
first two sums *verbatim*, so `potentialTerm n x y = R042 n x + M n (hardyPart y)` holds by `rfl`.

The index expansion `R042_expand` is proved from the actual tables: `spatialConnectionIndex j = j.succ`,
`seedA n = ![![0,0,0], ![n 1,0,0], ![-(n 0),0,0], ![0,0,0]]` and
`seedPhiReg n = ![![n 2,0,0], 0, 0, 0]`, so only the three generators `K 0`, `K 1`, `N 0` survive and
all three act on the single Lie contraction `lieAct ![1,0,0] x`.

Nothing here bounds anything or claims a Clifford relation; this file is the frozen interface the
packet's helper lanes read.
-/
import SingularDerivativeFinal041
import CliffordNN039

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWFull042

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The regular remainder, literally the first two sums of `potentialTerm` -/

/-- **`R042 n x`**: the two *bounded* blocks of the actual potential term, verbatim. -/
noncomputable def R042 (n : E3) (x : ValueVec) : ValueVec :=
  (∑ j : Fin 3, formAct (K j) (lieAct (seedA n (spatialConnectionIndex j)) x))
    + ∑ i : Fin 4, formAct (N i) (lieAct (seedPhiReg n i) x)

theorem R042_def (n : E3) (x : ValueVec) :
    R042 n x = (∑ j : Fin 3, formAct (K j) (lieAct (seedA n (spatialConnectionIndex j)) x))
      + ∑ i : Fin 4, formAct (N i) (lieAct (seedPhiReg n i) x) := rfl

/-- **The literal split of the frozen potential term.**  The singular block is the accepted
`KWSingular035.M` applied to the Hardy slots; everything else is `R042`. -/
theorem potentialTerm_split (n : E3) (x : ValueVec) (y : AngularValue) :
    potentialTerm n x y = R042 n x + M n (hardyPart y) := rfl

/-! ## 2. The single Lie contraction, and the index expansion -/

/-- The one Lie contraction all three surviving generators act on. -/
noncomputable def L042 (x : ValueVec) : ValueVec := lieAct ![1, 0, 0] x

theorem lie_scaled (c : ℝ) (x : ValueVec) : lieAct ![c, 0, 0] x = c • L042 x := by
  rw [L042, ← KWAngularOperator.lieAct_smul_left]
  congr 1
  funext k
  fin_cases k <;> simp

/-- **Index expansion of the actual remainder** (plan-042 index check).  `spatialConnectionIndex
j = j.succ`, so the connection part is `n₂ K₀ − n₁ K₁` in zero-based Lean indices, and the regular
Higgs part contributes `n₃ N₀`; every other seed row is zero. -/
theorem R042_expand (n : E3) (x : ValueVec) :
    R042 n x = n 1 • formAct (K 0) (L042 x) - n 0 • formAct (K 1) (L042 x)
      + n 2 • formAct (N 0) (L042 x) := by
  rw [R042_def, Fin.sum_univ_three, Fin.sum_univ_four]
  have hA0 : seedA n (spatialConnectionIndex 0) = ![n 1, 0, 0] := by
    simp [seedA, spatialConnectionIndex]
  have hA1 : seedA n (spatialConnectionIndex 1) = ![-(n 0), 0, 0] := by
    simp [seedA, spatialConnectionIndex]
  have hA2 : seedA n (spatialConnectionIndex 2) = ![0, 0, 0] := by
    simp [seedA, spatialConnectionIndex]
  have hP0 : seedPhiReg n 0 = ![n 2, 0, 0] := by simp [seedPhiReg]
  have hP1 : seedPhiReg n 1 = ![0, 0, 0] := by simp [seedPhiReg]
  have hP2 : seedPhiReg n 2 = ![0, 0, 0] := by simp [seedPhiReg]
  have hP3 : seedPhiReg n 3 = ![0, 0, 0] := by simp [seedPhiReg]
  rw [hA0, hA1, hA2, hP0, hP1, hP2, hP3]
  rw [lie_scaled, lie_scaled, lie_scaled, lie_scaled]
  simp only [KWPotentialSymmetry.formAct_smul, zero_smul, KWPotentialSymmetry.formAct_zero]
  module

end KWFull042

#print axioms KWFull042.R042
#print axioms KWFull042.potentialTerm_split
#print axioms KWFull042.R042_expand

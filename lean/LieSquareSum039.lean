/-
Packet 039, part 3: the last Lie-index identity needed for the structural form of `M²`.

`ad(e₀)² + ad(u n)² + ad(v n)² = (1 − s) P₀ − (1 + s)`,  `s = n₀² + n₁²`.

Reason it is exactly this: `ad(a)² w = a (a·w) − |a|² w`, and the three seeds `e₀, u n, v n`
are mutually orthogonal with `|e₀|² = 1`, `|u n|² = |v n|² = s`, so
`e₀e₀ᵀ + uuᵀ + vvᵀ = s·I + (1−s)·P₀` and the trace part contributes `−(1 + 2s)`.

Together with the six Clifford relations of `CliffordNN039` and `lieAct_jacobi`, this is the
complete ingredient list for `KWClifford039.M2Structure`, which remains recorded and unproved.
Verified beforehand as an exact identity over `Z[n₀,n₁]` in `computation/fiber_algebra_039.py`.
-/
import FiberLieAlgebra039

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWClifford039

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B KWSingular037
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

@[simp] theorem lieProj0_apply (x : ValueVec) (s : Slot) :
    lieProj0 x s = if s.2.2 = 0 then x s else 0 := rfl

/-- **The Lie-index square sum.**  `ad(e₀)² + ad(u)² + ad(v)² = (1−s) P₀ − (1+s)`. -/
theorem lieSum_sq (n : E3) (x : ValueVec) :
    lieAct ![1, 0, 0] (lieAct ![1, 0, 0] x)
      + lieAct (uSeed n) (lieAct (uSeed n) x)
      + lieAct (vSeed n) (lieAct (vSeed n) x)
      = (1 - (n 0 ^ 2 + n 1 ^ 2)) • lieProj0 x - (1 + (n 0 ^ 2 + n 1 ^ 2)) • x := by
  ext s
  obtain ⟨p, q, k⟩ := s
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, lieAct_apply,
    lieProj0_apply, bracket, uSeed, vSeed]
  fin_cases k <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> ring

end KWClifford039

#print axioms KWClifford039.lieSum_sq

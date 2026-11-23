/-
Packet 039, part 2: the two remaining fiber-algebra primitives for the annihilating cubic.

With `CliffordNN039` (the N-N Clifford relations, this packet) the structural route to
`KWCubic038A.CubicTarget` needs exactly two more ingredients, supplied here:

* `lieAct_jacobi` : `[ad φ, ad ψ] = ad (φ × ψ)` on the fiber -- the Lie-index half of the
  cross terms of `M²`.
* `M_compact`     : the literal `KWSingular035.M n` written with `n` moved INSIDE the Lie
  arguments, `M n = N₀ ad(e₀) + N₁ ad(u n) + N₂ ad(v n)` with `u n = (0, n₀, n₁)` and
  `v n = (0, -n₁, n₀)`.  This is the form in which the Clifford relations apply directly.

`M2Structure` is recorded as a `Prop` (exactly as packet 038 recorded `CubicTarget`) so that
no later module can drift away from the actual operator.  It is NOT proved here.

Exact-arithmetic provenance: `computation/fiber_algebra_039.py` verifies over `Z[n₀,n₁]`
that `M_compact` holds (residual 0), that `M2Structure` holds (residual 0) and that
`CubicTarget` holds (residual 0, all 576 entries), with four coefficient-mutation controls
whose residuals are explicitly nonzero.  That script is evidence, not a Lean proof.
-/
import CliffordNN039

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

/-! ## 1. The Lie-index Jacobi identity on the fiber -/

/-- **`[ad φ, ad ψ] = ad (φ × ψ)`**, applied form, on the literal `lieAct` of the accepted
interface.  Proved slot-by-slot from the literal `bracket`, exactly as `bracket_add_right`. -/
theorem lieAct_jacobi (φ ψ : Fin 3 → ℝ) (x : ValueVec) :
    lieAct φ (lieAct ψ x) - lieAct ψ (lieAct φ x) = lieAct (bracket φ ψ) x := by
  ext s
  obtain ⟨p, q, k⟩ := s
  simp only [PiLp.sub_apply, lieAct_apply, bracket]
  fin_cases k <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> ring

/-! ## 2. The two Lie seeds of the compact form -/

/-- `u n = (0, n₀, n₁)`: the Lie argument attached to `N 1`. -/
noncomputable def uSeed (n : E3) : Fin 3 → ℝ := ![0, n 0, n 1]

/-- `v n = (0, -n₁, n₀)`: the Lie argument attached to `N 2`. -/
noncomputable def vSeed (n : E3) : Fin 3 → ℝ := ![0, -(n 1), n 0]

theorem uSeed_split (n : E3) :
    uSeed n = n 0 • (![0, 1, 0] : Fin 3 → ℝ) + n 1 • (![0, 0, 1] : Fin 3 → ℝ) := by
  funext k; fin_cases k <;> simp [uSeed]

theorem vSeed_split (n : E3) :
    vSeed n = n 0 • (![0, 0, 1] : Fin 3 → ℝ) + n 1 • (![0, -1, 0] : Fin 3 → ℝ) := by
  funext k; fin_cases k <;> simp [vSeed]

/-! ## 3. The compact form of the actual `M` -/

/-- **`M n = N₀ ad(e₀) + N₁ ad(u n) + N₂ ad(v n)`** for the literal `KWSingular035.M`.

This is `KWSingular035B.M_affine` with the two scalars `n 0, n 1` pushed inside the Lie
argument; it is the form in which `CliffordNN039`'s Clifford relations apply to `M ∘ M`. -/
theorem M_compact (n : E3) (x : ValueVec) :
    M n x = formAct (N 0) (lieAct ![1, 0, 0] x)
      + formAct (N 1) (lieAct (uSeed n) x)
      + formAct (N 2) (lieAct (vSeed n) x) := by
  rw [M_affine n x, uSeed_split, vSeed_split, Mc_def, M0_def, M1_def]
  simp only [KWPotentialSymmetry.lieAct_add_left, KWPotentialSymmetry.lieAct_smul_left,
    KWPotentialSymmetry.formAct_add, KWPotentialSymmetry.formAct_smul, smul_add]
  abel

/-! ## 4. The recorded next target -/

/-- The Lie-index projection onto the first Lie component. -/
noncomputable def lieProj0 (x : ValueVec) : ValueVec :=
  (WithLp.equiv 2 _).symm (fun s : Slot => if s.2.2 = 0 then x s else 0)

/-- **The structural identity for `M²`** that the next packet must prove:

`M² = (1+s) I − (1−s) P₀ + N₀N₁ ad(v) − N₀N₂ ad(u) + s N₁N₂ ad(e₀)`,  `s = n₀² + n₁²`.

`s` is written out literally as `n 0 ^ 2 + n 1 ^ 2` rather than through a third local copy of
`sPar`; the accepted owners `KWCubic038A.sPar` and `KWFinite038.sPar` are definitionally this
expression, and the next packet should state the theorem against whichever it imports.

Verified as an exact identity over `Z[n₀,n₁]` in `computation/fiber_algebra_039.py`
(all 576 entries, residual 0).  It is recorded here, not proved, so no later module drifts. -/
def M2Structure : Prop :=
  ∀ (n : E3) (x : ValueVec),
    M n (M n x)
      = (1 + (n 0 ^ 2 + n 1 ^ 2)) • x - (1 - (n 0 ^ 2 + n 1 ^ 2)) • lieProj0 x
        + formAct (N 0) (formAct (N 1) (lieAct (vSeed n) x))
        - formAct (N 0) (formAct (N 2) (lieAct (uSeed n) x))
        + (n 0 ^ 2 + n 1 ^ 2) • formAct (N 1) (formAct (N 2) (lieAct ![1, 0, 0] x))

end KWClifford039

#print axioms KWClifford039.lieAct_jacobi
#print axioms KWClifford039.M_compact

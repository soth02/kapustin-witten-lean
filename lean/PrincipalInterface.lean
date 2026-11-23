/-
Packet 034, frozen interface for the principal angular-energy estimate.

Only abbreviations for ACTUAL quantities (no new mathematics):
* `d v r u j`  : the `j`-th tangential derivative block of the actual angular output.
* `L j k x`    : the composite fiber action `K_j (K_k x)`.
* `ET v r`     : the tangential-term energy on `σplus`.
* `W v r`      : the ordered-pair off-diagonal remainder built from `valueOutput` and `L`.

Convention reconciliation frozen here (plan section "Freeze the actual consumer"):
* commutator:  `D_j D_k - D_k D_j = n_j D_k - n_k D_j`  (accepted `angularDeriv_commutator`);
* transpose:   `K_j` skew, so `⟪K_j a, b⟫ = -⟪a, K_j b⟫`;
* off-diagonal antisymmetry:  `L k j = -L j k` for `j ≠ k` (Clifford anticommutation);
* target identity:  `ET = Egrad - W`.
-/
import AngularCommutator
import DerivativeProfileIBP

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPrincipal034

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- The `j`-th actual tangential-derivative fiber block at radius `r`, direction `u`. -/
noncomputable def d (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) (j : Fin 3) : ValueVec :=
  derivPart (angularOutput v r u) j

/-- The composite constant fiber action `L j k = K_j ∘ K_k`. -/
noncomputable def L (j k : Fin 3) (x : ValueVec) : ValueVec := formAct (K j) (formAct (K k) x)

/-- The tangential-term energy of the actual operator on the upper hemisphere. -/
noncomputable def ET (v : SliceCorrection) (r : ℝ) : ℝ :=
  ∫ u : sphere (0 : E3) 1, ‖tangentialTerm (angularOutput v r u)‖ ^ 2 ∂σplus

/-- The ordered-pair off-diagonal remainder. -/
noncomputable def W (v : SliceCorrection) (r : ℝ) : ℝ :=
  ∑ j : Fin 3, ∑ k : Fin 3,
    if j = k then 0
    else ∫ u : sphere (0 : E3) 1, (u : E3) j * ⟪valueOutput v r u, L j k (d v r u k)⟫_ℝ ∂σplus

/-! ## Literal slot bridge (rfl-level, frozen) -/

theorem d_apply (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) (j : Fin 3) (s : Slot) :
    d v r u j s = angularDeriv (slotFun v s) u r j := rfl

theorem valueOutput_apply' (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) (s : Slot) :
    valueOutput v r u s = slotFun v s (polarR r u) := rfl

theorem L_apply (j k : Fin 3) (x : ValueVec) (s : Slot) :
    L j k x s = ∑ f : FormSlot, K j (formIdx (s.1, s.2.1)) (formIdx f)
        * (formAct (K k) x) (f.1, f.2, s.2.2) := rfl

/-- `Egrad` is the integral of the diagonal sum of `d`. -/
theorem Egrad_eq (v : SliceCorrection) (r : ℝ) :
    Egrad v r = ∫ u : sphere (0 : E3) 1, ∑ j : Fin 3, ‖d v r u j‖ ^ 2 ∂σplus := rfl

/-- `tangentialTerm` of the actual angular output, written with `d`. -/
theorem tangentialTerm_eq (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    tangentialTerm (angularOutput v r u) = ∑ j : Fin 3, formAct (K j) (d v r u j) := rfl

end KWPrincipal034

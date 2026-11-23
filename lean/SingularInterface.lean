/-
Packet 035, frozen interface for the singular-potential energy identity.

Only abbreviations for ACTUAL quantities (no new mathematics).  Every constant below unfolds to
the accepted `seedPhiSing` / `formAct` / `lieAct` / `K` / `N` / `gammaFiber` data of review 014.

* `Mc x`        : the `n`-independent block `N₀ ad(1,0,0)` of the singular Higgs action.
* `M0 x, M1 x`  : the coefficients of `n₀` and `n₁` in that action.
* `M n x`       : `∑_{i<4} N_i ad(Φ_i^sing(n)) x`, the actual singular potential block.
* `dM j n x`    : the tangential `j`-derivative of `n ↦ M n x` at fixed fiber vector `x`.
* `A n x`       : `∑_j K_j (δ_{j2} - n_j n_2) x = K_2 x - n_2 Γ(n) x`.
* `C n x`       : `(∑_j K_j (dM j n x)) - 2 Γ(n) (M n x)`, the cross-term fiber operator.
* `S v r u`     : the actual tangential term plus the actual singular term `h⁻¹ M(n) x`.
* `ES, EM, EC`  : the three hemisphere integrals of the target identity.

Literal reconciliations frozen here (plan section "Exact mathematical contract"):
* `n` is `(u : E3)` for `u : sphere (0 : E3) 1`; `h` is `n 2`; `x` is `valueOutput v r u`;
  `T` is `tangentialTerm (angularOutput v r u)`.
* the plan's `2 • gammaFiber n (M n x)` is written `(2 : ℝ) • gammaFiber n (M n x)`
  (real scalar action on the fiber Hilbert space `ValueVec`, not `ℕ`-smul).
* the plan's `h • gammaFiber n x` inside `A` is `n 2 • gammaFiber n x`.
* the derivative convention is the accepted radius-free `D_j n_k = δ_{jk} - n_j n_k`
  (review 032 `angularDeriv_ncoord` / `angularDeriv_coordMul`).
-/
import PrincipalInterface

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSingular035

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The singular potential block and its affine pieces -/

/-- The `n`-independent block of the singular Higgs action: `N₀ ad(1,0,0)`. -/
noncomputable def Mc (x : ValueVec) : ValueVec := formAct (N 0) (lieAct ![1, 0, 0] x)

/-- The coefficient of `n 0` in the singular Higgs action. -/
noncomputable def M0 (x : ValueVec) : ValueVec :=
  formAct (N 1) (lieAct ![0, 1, 0] x) + formAct (N 2) (lieAct ![0, 0, 1] x)

/-- The coefficient of `n 1` in the singular Higgs action. -/
noncomputable def M1 (x : ValueVec) : ValueVec :=
  formAct (N 1) (lieAct ![0, 0, 1] x) + formAct (N 2) (lieAct ![0, -1, 0] x)

/-- **The actual singular potential fiber block** `∑_{i<4} N_i ad(Φ_i^sing(n))`. -/
noncomputable def M (n : E3) (x : ValueVec) : ValueVec :=
  ∑ i : Fin 4, formAct (N i) (lieAct (seedPhiSing n i) x)

/-- The tangential `j`-derivative of `n ↦ M n x` at fixed `x`, in the accepted radius-free
convention `D_j n_k = δ_{jk} - n_j n_k`. -/
noncomputable def dM (j : Fin 3) (n : E3) (x : ValueVec) : ValueVec :=
  ((if j = 0 then (1 : ℝ) else 0) - n j * n 0) • M0 x
    + ((if j = 1 then (1 : ℝ) else 0) - n j * n 1) • M1 x

/-! ## 2. The two fiber operators of the identity -/

/-- `A n = ∑_j K_j (δ_{j2} - n_j n_2) = K_2 - n_2 Γ(n)`: the operator produced by the
weighted integration by parts at the seam `D_j (1/h)`. -/
noncomputable def A (n : E3) (x : ValueVec) : ValueVec :=
  formAct (K 2) x - n 2 • gammaFiber n x

/-- `C n = (∑_j K_j ∘ dM j n) - 2 Γ(n) ∘ M n`: the surviving cross-term operator. -/
noncomputable def C (n : E3) (x : ValueVec) : ValueVec :=
  (∑ j : Fin 3, formAct (K j) (dM j n x)) - (2 : ℝ) • gammaFiber n (M n x)

/-! ## 3. The actual sampled objects and the three energies -/

/-- The actual tangential term plus the actual singular term at radius `r`, direction `u`. -/
noncomputable def S (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) : ValueVec :=
  tangentialTerm (angularOutput v r u)
    + ((u : E3) 2)⁻¹ • M (u : E3) (valueOutput v r u)

/-- The energy of the actual signed singular sum on the upper hemisphere. -/
noncomputable def ES (v : SliceCorrection) (r : ℝ) : ℝ :=
  ∫ u : sphere (0 : E3) 1, ‖S v r u‖ ^ 2 ∂σplus

/-- The squared-potential energy, in the form produced by the weighted identity. -/
noncomputable def EM (v : SliceCorrection) (r : ℝ) : ℝ :=
  ∫ u : sphere (0 : E3) 1,
    ⟪valueOutput v r u,
      M (u : E3) (M (u : E3) (valueOutput v r u))
        - A (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ / ((u : E3) 2) ^ 2 ∂σplus

/-- The cross-term energy, in the form produced by the weighted identity. -/
noncomputable def EC (v : SliceCorrection) (r : ℝ) : ℝ :=
  ∫ u : sphere (0 : E3) 1,
    ⟪valueOutput v r u, C (u : E3) (valueOutput v r u)⟫_ℝ / ((u : E3) 2) ∂σplus

/-! ## 4. Literal source bridges (rfl-level, frozen) -/

theorem M_def (n : E3) (x : ValueVec) :
    M n x = ∑ i : Fin 4, formAct (N i) (lieAct (seedPhiSing n i) x) := rfl

theorem S_def (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    S v r u = tangentialTerm (angularOutput v r u)
      + ((u : E3) 2)⁻¹ • M (u : E3) (valueOutput v r u) := rfl

theorem A_def (n : E3) (x : ValueVec) : A n x = formAct (K 2) x - n 2 • gammaFiber n x := rfl

theorem C_def (n : E3) (x : ValueVec) :
    C n x = (∑ j : Fin 3, formAct (K j) (dM j n x)) - (2 : ℝ) • gammaFiber n (M n x) := rfl

/-- `S` is built from the same tangential block the principal estimate bounds. -/
theorem tangential_of_S (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    tangentialTerm (angularOutput v r u) = ∑ j : Fin 3, formAct (K j) (d v r u j) := rfl

/-- The `ET` of review 034 is the tangential energy appearing in the target identity. -/
theorem ET_def (v : SliceCorrection) (r : ℝ) :
    ET v r = ∫ u : sphere (0 : E3) 1, ‖tangentialTerm (angularOutput v r u)‖ ^ 2 ∂σplus := rfl

/-- Literal slot bridge for the actual sampled value. -/
theorem valueOutput_slot (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) (s : Slot) :
    valueOutput v r u s = slotFun v s (polarR r u) := rfl

/-- Literal slot bridge for the actual tangential derivative block. -/
theorem d_slot (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) (j : Fin 3) (s : Slot) :
    d v r u j s = angularDeriv (slotFun v s) u r j := rfl

/-- The height used throughout is the third sphere coordinate. -/
theorem height_eq (u : sphere (0 : E3) 1) : (u : E3) 2 = (u : E3) 2 := rfl

end KWSingular035

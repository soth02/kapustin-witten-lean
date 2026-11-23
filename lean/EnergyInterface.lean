import GraphSymmetry

/-! # Packet 022 frozen interface: the actual angular energy `Q` and its algebraic reductions

Frozen before helper dispatch (plan `work/auto-kw-angular-review-021/NEXT-PLAN.md`, slot 6 of
`angular-017-026`).  Nothing here proves positivity.  It fixes

* `Q g = ‖B g‖² + ⟪J g, B g⟫_ℝ` on the accepted max-product-norm graph `G`, and the literal core target
  `CoreEnergyNonneg` (a target, never a supplier); `angularFormNonneg_iff` ties `Q` to the literal consumer
  predicate `KWCRadialQuadratic.AngularFormNonneg J B` definitionally;
* `D g = -(B g) - J g`, the Dirac-type part of `B` (fibre `Γ(n)(T + V(n))`), so `B = -D - J`;
* `Q_eq_D_form`, `Q_square`, `Q_lower`, `Q_nonneg_iff`: pure inner-product algebra on `ValueL2`, valid for every
  `g : G` — the completed square `Q g = ‖D g + ½ J g‖² − ¼‖J g‖²` has the explicit **negative** remainder
  `−¼‖J g‖²`; positivity of `Q` is *equivalent* to `½‖J g‖ ≤ ‖(D + ½J) g‖`;
* `core_quadratic_reduction`: `Q (corePoint hv hr)` equals the `σplus` integral of the fibre energy
  `‖bFiber‖² + ⟪x, bFiber⟫`, with integrability supplied before the integral is distributed;
* `fiber_energy_expand` / `core_quadratic_fiber`: the fibre energy equals `‖T+V‖² + ⟪Γ(T+V), x⟫` using only the
  accepted `‖Γ(u) z‖ = ‖z‖` on the sphere (no skewness, no IBP).

`σplus`, the 24-slot Euclidean pairing, `G`, `J`, `A`, `B`, `bFiber`, `gammaFiber`, `tangentialTerm`, `potentialTerm`
are the accepted objects (reviews 011/014/016/021). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWAngularCoreEnergy

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWAngularCoreUnique KWCRadialInterface KWCRadialQuadratic KWCRadialEstimate
open KWAngularCoreSymmetry
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- **The actual angular energy** on the accepted graph. -/
def Q (g : G) : ℝ := ‖B g‖ ^ 2 + ⟪J g, B g⟫_ℝ

/-- **Direct target** (frozen; never assumed): the core energy is nonnegative at every actual `corePoint`. -/
def CoreEnergyNonneg : Prop :=
  ∀ {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r), 0 ≤ Q (corePoint hv hr)

/-- The literal consumer predicate is exactly `∀ g, 0 ≤ Q g` (definitional). -/
theorem angularFormNonneg_iff : AngularFormNonneg J B ↔ ∀ g : G, 0 ≤ Q g := Iff.rfl

/-- The Dirac-type part `D = -B - J` (its fibre is `Γ(n)(T + V(n))`, see `bFiber_expand`). -/
def D (g : G) : ValueL2 := -(B g) - J g

theorem B_eq_D (g : G) : B g = -(D g) - J g := by unfold D; abel

/-- Pure inner-product algebra used both on `ValueL2` and on the fibre `ValueVec`. -/
theorem energy_algebra {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a x : F) :
    ‖-a - x‖ ^ 2 + ⟪x, -a - x⟫_ℝ = ‖a‖ ^ 2 + ⟪a, x⟫_ℝ := by
  have h1 : ‖-a - x‖ = ‖a + x‖ := by rw [← norm_neg]; congr 1; abel
  rw [h1, norm_add_sq_real, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_comm a x]
  ring

/-- `Q g = ‖D g‖² + ⟪D g, J g⟫_ℝ` for every graph element. -/
theorem Q_eq_D_form (g : G) : Q g = ‖D g‖ ^ 2 + ⟪D g, J g⟫_ℝ := by
  unfold Q; rw [B_eq_D g]; exact energy_algebra (D g) (J g)

/-- **Completed square with its explicit negative remainder.** -/
theorem Q_square (g : G) : Q g = ‖D g + (1 / 2 : ℝ) • J g‖ ^ 2 - (1 / 4) * ‖J g‖ ^ 2 := by
  have h : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by rw [Real.norm_eq_abs, abs_of_pos]; norm_num
  rw [Q_eq_D_form, norm_add_sq_real, norm_smul, real_inner_smul_right, h]
  ring

/-- Gårding-type lower bound on all of `G`: `Q g ≥ −¼‖J g‖²`.  This is **not** positivity. -/
theorem Q_lower (g : G) : -(1 / 4) * ‖J g‖ ^ 2 ≤ Q g := by
  rw [Q_square]
  have := sq_nonneg ‖D g + (1 / 2 : ℝ) • J g‖
  linarith

/-- Positivity of `Q g` is equivalent to the lower bound `½‖J g‖ ≤ ‖(D + ½ J) g‖`. -/
theorem Q_nonneg_iff (g : G) :
    0 ≤ Q g ↔ (1 / 2) * ‖J g‖ ≤ ‖D g + (1 / 2 : ℝ) • J g‖ := by
  rw [Q_square]
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self (norm_nonneg _) hlt
    nlinarith
  · intro h
    have := mul_le_mul h h (by positivity) (norm_nonneg _)
    nlinarith

/-- The squared fibre norm of `B` at a core point is integrable (from the actual `B` L2 representative). -/
theorem integrable_core_bFiber_sq {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ‖bFiber (u : E3) (valueOutput v r u) (angularOutput v r u)‖ ^ 2) σplus := by
  have h0 : Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪(B (corePoint hv hr)) u, (B (corePoint hv hr)) u⟫_ℝ) σplus :=
    L2.integrable_inner _ _
  refine h0.congr ?_
  filter_upwards [B_represents (corePoint hv hr), valueRep_represents hv r, angularRep_represents hv r]
    with u hu1 hu2 hu3
  show ⟪B (corePoint hv hr) u, B (corePoint hv hr) u⟫_ℝ = _
  rw [hu1]
  show ⟪bFiber (u : E3) (valueRep hv r u) (angularRep hv r u),
      bFiber (u : E3) (valueRep hv r u) (angularRep hv r u)⟫_ℝ = _
  rw [hu2, hu3, real_inner_self_eq_norm_sq]

/-- `‖B (corePoint hv hr)‖²` as the `σplus` integral of the squared fibre norm. -/
theorem core_normsq_reduction {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    ‖B (corePoint hv hr)‖ ^ 2
      = ∫ u : sphere (0 : E3) 1, ‖bFiber (u : E3) (valueOutput v r u) (angularOutput v r u)‖ ^ 2 ∂σplus := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [B_represents (corePoint hv hr), valueRep_represents hv r, angularRep_represents hv r]
    with u hu1 hu2 hu3
  show ⟪B (corePoint hv hr) u, B (corePoint hv hr) u⟫_ℝ = _
  rw [hu1]
  show ⟪bFiber (u : E3) (valueRep hv r u) (angularRep hv r u),
      bFiber (u : E3) (valueRep hv r u) (angularRep hv r u)⟫_ℝ = _
  rw [hu2, hu3, real_inner_self_eq_norm_sq]

/-- **Core quadratic reduction**: `Q (corePoint hv hr)` is the `σplus` integral (same measure) of the fibre energy.
Integrability of both summands is supplied before the integral is distributed. -/
theorem core_quadratic_reduction {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    Q (corePoint hv hr)
      = ∫ u : sphere (0 : E3) 1,
          (‖bFiber (u : E3) (valueOutput v r u) (angularOutput v r u)‖ ^ 2
            + ⟪valueOutput v r u, bFiber (u : E3) (valueOutput v r u) (angularOutput v r u)⟫_ℝ) ∂σplus := by
  unfold Q
  rw [core_normsq_reduction hv hr, coreInner_reduction hv hv hr hr]
  exact (integral_add (integrable_core_bFiber_sq hv hr) (integrable_core_value_bFiber_right hv hv hr hr)).symm

/-- Fibre energy with the actual `bFiber = -Γ(T+V) - x`: only `‖Γ(u) z‖ = ‖z‖` is used. -/
theorem fiber_energy_expand (u : sphere (0 : E3) 1) (x : ValueVec) (y : AngularValue) :
    ‖bFiber (u : E3) x y‖ ^ 2 + ⟪x, bFiber (u : E3) x y⟫_ℝ
      = ‖tangentialTerm y + potentialTerm (u : E3) x y‖ ^ 2
        + ⟪gammaFiber (u : E3) (tangentialTerm y + potentialTerm (u : E3) x y), x⟫_ℝ := by
  rw [bFiber_expand, energy_algebra, gammaFiber_norm_sphere]

/-- `Q` at a core point as the integral of `‖T+V‖² + ⟪Γ(T+V), x⟫` (all coefficients literal). -/
theorem core_quadratic_fiber {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    Q (corePoint hv hr)
      = ∫ u : sphere (0 : E3) 1,
          (‖tangentialTerm (angularOutput v r u) + potentialTerm (u : E3) (valueOutput v r u) (angularOutput v r u)‖ ^ 2
            + ⟪gammaFiber (u : E3) (tangentialTerm (angularOutput v r u)
                + potentialTerm (u : E3) (valueOutput v r u) (angularOutput v r u)), valueOutput v r u⟫_ℝ) ∂σplus := by
  rw [core_quadratic_reduction hv hr]
  congr 1
  funext u
  exact fiber_energy_expand u _ _

end KWAngularCoreEnergy

#print axioms KWAngularCoreEnergy.Q_square
#print axioms KWAngularCoreEnergy.Q_nonneg_iff
#print axioms KWAngularCoreEnergy.core_quadratic_reduction
#print axioms KWAngularCoreEnergy.core_quadratic_fiber

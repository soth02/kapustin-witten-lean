import CJointCurveInterface

/-! # Packet 012, helper A: smoothness of the joint curve inside the closed subspace

A curve `p : ℝ → E` with values in a submodule `S` restricts to `restrictCurve p hp : ℝ → S`.  Because
the inclusion is an isometry, the restricted curve has derivative `⟨d, hd⟩` whenever `p` has derivative
`d` and `d ∈ S`.  **Derivative membership** is the one genuinely closed-subspace step: every slope
`(r' - r)⁻¹ • (p r' - p r)` lies in the submodule, the derivative is their limit, and `S` is closed.
Iterating over every finite order (as in the accepted `KWValueSmooth.contDiff_curveOf_nat`) gives
`C^∞` of the restricted curve.  The general lemmas are instantiated at once on the actual
`closedGraph` (closed by `isClosed_closedGraph`) and the frozen `jointCurve`, which is literally
`restrictCurve (ambientPair hv) (ambientPair_mem hv)`. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularJointAdmission

open MeasureTheory Measure Set Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets
open KWAngularCarrier KWValueCarrier KWValueSmooth KWAngularSmooth
open KWAngularCoreUnique KWAngularCoreLinear KWAngularClosedGraph KWRegularityImports
open scoped ContDiff

/-! ## 1. General closed-subspace lemmas -/

section ClosedSubspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Submodule ℝ E}

/-- The restriction of a curve with values in `S` to an `S`-valued curve. -/
noncomputable def restrictCurve (p : ℝ → E) (hp : ∀ r, p r ∈ S) : ℝ → S := fun r => ⟨p r, hp r⟩

@[simp] theorem restrictCurve_coe (p : ℝ → E) (hp : ∀ r, p r ∈ S) (r : ℝ) :
    ((restrictCurve p hp r : S) : E) = p r := rfl

/-- The restricted curve has derivative `⟨d, hd⟩` whenever the ambient curve has derivative `d ∈ S`:
the inclusion is an isometry, so both first-order remainders have the same norm. -/
theorem hasDerivAt_restrictCurve {p : ℝ → E} (hp : ∀ r, p r ∈ S) {d : E} (hd : d ∈ S) {r : ℝ}
    (h : HasDerivAt p d r) : HasDerivAt (restrictCurve p hp) ⟨d, hd⟩ r := by
  rw [hasDerivAt_iff_isLittleO] at h ⊢
  rw [← Asymptotics.isLittleO_norm_left] at h ⊢
  refine h.congr_left (fun r' => ?_)
  rw [Submodule.coe_norm, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_smul]
  rfl

/-- **Derivative membership.**  Slopes of a curve with values in a submodule lie in the submodule;
the derivative is their limit along `𝓝[≠] r`; a closed submodule contains that limit. -/
theorem deriv_mem_of_isClosed (hS : IsClosed (S : Set E)) {p : ℝ → E} (hp : ∀ r, p r ∈ S) {r : ℝ}
    (h : DifferentiableAt ℝ p r) : deriv p r ∈ S := by
  have htend : Tendsto (slope p r) (𝓝[≠] r) (𝓝 (deriv p r)) :=
    hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt
  have hmem : ∀ r', slope p r r' ∈ S := fun r' => by
    rw [slope_def_module]
    exact S.smul_mem _ (S.sub_mem (hp r') (hp r))
  exact hS.mem_of_tendsto htend (Eventually.of_forall hmem)

/-- Every finite order, by iterating the derivative formula. -/
theorem contDiff_restrictCurve_nat (hS : IsClosed (S : Set E)) (n : ℕ) :
    ∀ (p : ℝ → E) (hp : ∀ r, p r ∈ S), ContDiff ℝ (∞ : WithTop ℕ∞) p →
      ContDiff ℝ n (restrictCurve p hp) := by
  induction n with
  | zero =>
    intro p hp hc
    exact_mod_cast contDiff_zero.mpr (hc.continuous.subtype_mk hp)
  | succ n ih =>
    intro p hp hc
    have hdiff : ∀ r, DifferentiableAt ℝ p r := fun r => hc.differentiable (by simp) r
    have hmem : ∀ r, deriv p r ∈ S := fun r => deriv_mem_of_isClosed hS hp (hdiff r)
    have hder : ∀ r, HasDerivAt (restrictCurve p hp) ⟨deriv p r, hmem r⟩ r :=
      fun r => hasDerivAt_restrictCurve hp (hmem r) (hdiff r).hasDerivAt
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun r => (hder r).differentiableAt, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    have hd : deriv (restrictCurve p hp) = restrictCurve (deriv p) hmem :=
      funext fun r => (hder r).deriv
    rw [hd]
    exact ih (deriv p) hmem (contDiff_infty_iff_deriv.mp hc).2

/-- **Closed-subspace smoothness.**  A `C^∞` curve with values in a closed submodule is `C^∞` as a
curve in that submodule. -/
theorem contDiff_restrictCurve (hS : IsClosed (S : Set E)) {p : ℝ → E} (hp : ∀ r, p r ∈ S)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) p) : ContDiff ℝ (∞ : WithTop ℕ∞) (restrictCurve p hp) :=
  contDiff_infty.mpr fun n => contDiff_restrictCurve_nat hS n p hp hc

end ClosedSubspace

/-! ## 2. Instantiation on the actual completed graph and the frozen joint curve -/

variable {v : SliceCorrection}

theorem jointCurve_eq_restrictCurve (hv : SliceCore v) :
    jointCurve hv = restrictCurve (ambientPair hv) (ambientPair_mem hv) := rfl

/-- The derivative of the ambient pair stays in the closed graph, at every real radius. -/
theorem deriv_ambientPair_mem (hv : SliceCore v) (r : ℝ) : deriv (ambientPair hv) r ∈ closedGraph :=
  deriv_mem_of_isClosed isClosed_closedGraph (ambientPair_mem hv)
    ((ambientPair_contDiff hv).differentiable (by simp) r)

theorem hasDerivAt_jointCurve (hv : SliceCore v) (r : ℝ) :
    HasDerivAt (jointCurve hv) ⟨deriv (ambientPair hv) r, deriv_ambientPair_mem hv r⟩ r :=
  hasDerivAt_restrictCurve (ambientPair_mem hv) (deriv_ambientPair_mem hv r)
    ((ambientPair_contDiff hv).differentiable (by simp) r).hasDerivAt

theorem deriv_jointCurve_val (hv : SliceCore v) (r : ℝ) :
    ((deriv (jointCurve hv) r : G) : ValueL2 × AngularL2) = deriv (ambientPair hv) r := by
  rw [(hasDerivAt_jointCurve hv r).deriv]

/-- **The joint curve is `C^∞` in `G`**, from the accepted component smoothness and closedness of
the completed graph; no smoothness of the subtype curve is assumed. -/
theorem jointCurve_contDiff (hv : SliceCore v) : ContDiff ℝ (∞ : WithTop ℕ∞) (jointCurve hv) :=
  contDiff_restrictCurve isClosed_closedGraph (ambientPair_mem hv) (ambientPair_contDiff hv)

end KWAngularJointAdmission

#print axioms KWAngularJointAdmission.contDiff_restrictCurve
#print axioms KWAngularJointAdmission.deriv_mem_of_isClosed
#print axioms KWAngularJointAdmission.jointCurve_contDiff

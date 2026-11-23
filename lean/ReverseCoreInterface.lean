import EnergyInterface

/-! # Packet 023 frozen interface: reverse core obligations on actual core points

Frozen before helper dispatch (plan `work/auto-kw-angular-review-022/NEXT-PLAN.md`, slot 7 of
`angular-017-026`).  Nothing here proves the reverse graph bound.  It fixes

* `CoreReverseBound CZ`: the literal restriction of the frozen consumer
  `∃ CZ, 0 ≤ CZ ∧ KWCRadialEstimate.AngularGraphBound A J B CZ` to **every** actual `corePoint hv hr`, with one
  `CZ` independent of the field `v` and the sampling radius `r`.  It is an explicit **open predicate**, never a
  supplied hypothesis disguised as a proved estimate;
* the named core energies on actual core points, all `σplus` integrals with real fibres and the actual height `u 2`:
  `E0` (value norm squared), `EB` (operator norm squared), `Egrad` (sum of the three squared `derivPart` norms),
  `Ehardy` (squared `hardyPart` norm) and `Ecollar` (value norm squared divided by the height);
* the three candidate analytic inputs as explicit open predicates: `DerivativeLowerBound c C0 C1`, `HardyBound H`,
  `CollarCauchy` (height version).  None is proved or assumed here;
* the **fibre slot identity** `angularValue_norm_sq_split`: `‖y‖² = Σ_j ‖derivPart y j‖² + ‖hardyPart y‖²` for the real
  `L²`-sum Euclidean norm of `AngularValue` (not a finite Pi supremum norm); the Hardy-slot/value relation
  `hardyPart_norm_sq_core`; and the value/operator bridges `E0_eq`, `EB_eq` from the accepted representatives.

`σplus`, `G`, `J`, `A`, `B`, `bFiber`, `derivPart`, `hardyPart`, `valueOutput`, `angularOutput`, `corePoint` are the accepted
objects (reviews 001/002/011/014/021/022).  `B_norm_le` has the opposite direction and is not used. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWReverseCore

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWAngularCoreUnique KWCRadialInterface KWCRadialQuadratic KWCRadialEstimate
open KWAngularCoreSymmetry KWAngularCoreEnergy
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The frozen open predicate -/

/-- **Frozen open predicate.**  The reverse graph bound restricted to every actual core point, with one constant
`CZ` independent of `v` and `r`.  A target, never a supplier. -/
def CoreReverseBound (CZ : ℝ) : Prop :=
  ∀ {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r),
    ‖A (corePoint hv hr)‖ ^ 2 ≤ CZ * (‖B (corePoint hv hr)‖ ^ 2 + ‖J (corePoint hv hr)‖ ^ 2)

/-- The literal final consumer restricts to `CoreReverseBound` (the trivial direction). -/
theorem coreReverseBound_of_graphBound {CZ : ℝ} (h : AngularGraphBound A J B CZ) : CoreReverseBound CZ :=
  fun {_} hv {_} hr => h (corePoint hv hr)

/-! ## 2. Named core energies (all on `σplus`, real fibres, actual height `u 2`) -/

/-- Value energy `∫ ‖x‖²`. -/
def E0 (v : SliceCorrection) (r : ℝ) : ℝ :=
  ∫ u : sphere (0 : E3) 1, ‖valueOutput v r u‖ ^ 2 ∂σplus

/-- Operator energy `∫ ‖bFiber‖²`. -/
def EB (v : SliceCorrection) (r : ℝ) : ℝ :=
  ∫ u : sphere (0 : E3) 1, ‖bFiber (u : E3) (valueOutput v r u) (angularOutput v r u)‖ ^ 2 ∂σplus

/-- Derivative energy `∫ Σ_j ‖derivPart j‖²` (the three actual tangential-derivative slot blocks). -/
def Egrad (v : SliceCorrection) (r : ℝ) : ℝ :=
  ∫ u : sphere (0 : E3) 1, ∑ j : Fin 3, ‖derivPart (angularOutput v r u) j‖ ^ 2 ∂σplus

/-- Hardy energy `∫ ‖hardyPart‖²` (the actual Hardy slot block, `x / u 2`). -/
def Ehardy (v : SliceCorrection) (r : ℝ) : ℝ :=
  ∫ u : sphere (0 : E3) 1, ‖hardyPart (angularOutput v r u)‖ ^ 2 ∂σplus

/-- Collar energy, **height version**: `∫ ‖x‖² / (u 2)` with the actual height and the same measure `σplus`.
Source latitude `s` is not definitionally this height; any `s`-weighted variant needs its own comparison. -/
def Ecollar (v : SliceCorrection) (r : ℝ) : ℝ :=
  ∫ u : sphere (0 : E3) 1, ‖valueOutput v r u‖ ^ 2 / (u : E3) 2 ∂σplus

/-! ## 3. The three candidate analytic inputs, as explicit open predicates -/

/-- Candidate input 1: derivative lower bound `c·Egrad ≤ EB + C0·E0 + C1·Ecollar` on all actual core fields. -/
def DerivativeLowerBound (c C0 C1 : ℝ) : Prop :=
  ∀ {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r),
    c * Egrad v r ≤ EB v r + C0 * E0 v r + C1 * Ecollar v r

/-- Candidate input 2: Hardy bound `Ehardy ≤ H·Egrad` on all actual core fields. -/
def HardyBound (H : ℝ) : Prop :=
  ∀ {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r), Ehardy v r ≤ H * Egrad v r

/-- Candidate input 3 (height version): weighted Cauchy step `Ecollar ≤ √(Ehardy · E0)`. -/
def CollarCauchy : Prop :=
  ∀ {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r),
    Ecollar v r ≤ Real.sqrt (Ehardy v r * E0 v r)

/-! ## 4. Fibre slot identity and Hardy-slot relation -/

/-- **Fibre slot identity** for the real `L²`-sum Euclidean norm of `AngularValue`. -/
theorem angularValue_norm_sq_split (y : AngularValue) :
    ‖y‖ ^ 2 = (∑ j : Fin 3, ‖derivPart y j‖ ^ 2) + ‖hardyPart y‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, derivPart_apply, hardyPart_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_comm

/-- Each derivative block is dominated by the full fibre norm. -/
theorem derivPart_norm_sq_le (y : AngularValue) (j : Fin 3) : ‖derivPart y j‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [angularValue_norm_sq_split]
  have h : ‖derivPart y j‖ ^ 2 ≤ ∑ i : Fin 3, ‖derivPart y i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin 3 => ‖derivPart y i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : 0 ≤ ‖hardyPart y‖ ^ 2 := sq_nonneg _
  linarith

/-- The Hardy block is dominated by the full fibre norm. -/
theorem hardyPart_norm_sq_le (y : AngularValue) : ‖hardyPart y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [angularValue_norm_sq_split]
  exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- At an actual core point the Hardy block is the value divided by the height (accepted `hardyPart_angularOutput_eq`). -/
theorem hardyPart_norm_sq_core (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    ‖hardyPart (angularOutput v r u)‖ ^ 2 = ‖valueOutput v r u‖ ^ 2 / ((u : E3) 2) ^ 2 := by
  rw [KWAngularOperator.hardyPart_angularOutput_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  ring

/-! ## 5. Value and operator bridges (accepted representatives, same `σplus`) -/

/-- `E0` is the squared `ValueL2` norm of the actual value projection. -/
theorem E0_eq {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    ‖J (corePoint hv hr)‖ ^ 2 = E0 v r := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [valueRep_represents hv r] with u hu
  show ⟪J (corePoint hv hr) u, J (corePoint hv hr) u⟫_ℝ = _
  rw [J_corePoint]
  show ⟪valueRep hv r u, valueRep hv r u⟫_ℝ = _
  rw [hu, real_inner_self_eq_norm_sq]

/-- `EB` is the squared `ValueL2` norm of the actual operator output (accepted `core_normsq_reduction`). -/
theorem EB_eq {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    ‖B (corePoint hv hr)‖ ^ 2 = EB v r := core_normsq_reduction hv hr

theorem E0_nonneg {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) : 0 ≤ E0 v r := by
  rw [← E0_eq hv hr]; positivity

theorem EB_nonneg {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) : 0 ≤ EB v r := by
  rw [← EB_eq hv hr]; positivity

end KWReverseCore

#print axioms KWReverseCore.angularValue_norm_sq_split
#print axioms KWReverseCore.hardyPart_norm_sq_core
#print axioms KWReverseCore.E0_eq
#print axioms KWReverseCore.EB_eq

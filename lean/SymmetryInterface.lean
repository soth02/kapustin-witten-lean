import HemisphereTangentialPairing
import CoreInnerReduction

/-! # Packet 021 frozen interface: core symmetry propositions and shared fibre facts

Frozen before helper dispatch (plan `work/auto-kw-angular-review-020/NEXT-PLAN.md`, slot 5 of
`angular-017-026`).  Nothing here proves symmetry.  It fixes

* `CoreFiberPairing` — Helper A's literal target: the reduced `σplus` integral identity for the frozen
  `bFiber` against the actual value outputs of two independent core fields/radii;
* `CoreSymmetric` — the literal core symmetry of `J`/`B` at actual `corePoint`s (parent supplies it from
  Helper A's identity through the accepted 016 reductions);
* `bFiber_expand`, `gammaFiber_add`, `gammaFiber_neg` — finite fibre algebra of the accepted 014 `bFiber`
  (`bFiber n x y = -(gammaFiber n (tangentialTerm y + potentialTerm n x y)) - x`, definitional);
* `ae_pos_height` — `σplus`-a.e. directions lie in the open upper hemisphere (`0 < u 2`), the hypothesis of
  the accepted 018 potential identity;
* `corePoint_of_corePair` — a graph point in the literal core carrier is an actual `corePoint`.

`σplus`, the 24-slot Euclidean pairing, `G` (maximum product norm), `J`, `A`, `B` are the accepted objects. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWAngularCoreSymmetry

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWAngularCoreUnique KWCRadialInterface
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- **Helper A target** (frozen): the reduced fibre pairing identity with the literal `bFiber`, actual
`σplus`, independent core fields and independent positive radii. -/
def CoreFiberPairing : Prop :=
  ∀ {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) {r s : ℝ} (hr : 0 < r) (hs : 0 < s),
    (∫ u : sphere (0 : E3) 1,
        ⟪bFiber (u : E3) (valueOutput v r u) (angularOutput v r u), valueOutput w s u⟫_ℝ ∂σplus)
      = ∫ u : sphere (0 : E3) 1,
          ⟪valueOutput v r u, bFiber (u : E3) (valueOutput w s u) (angularOutput w s u)⟫_ℝ ∂σplus

/-- **Core symmetry proposition** (frozen; Helper B's sole hypothesis, supplied by the parent). -/
def CoreSymmetric : Prop :=
  ∀ {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) {r s : ℝ} (hr : 0 < r) (hs : 0 < s),
    ⟪J (corePoint hv hr), B (corePoint hw hs)⟫_ℝ = ⟪B (corePoint hv hr), J (corePoint hw hs)⟫_ℝ

theorem bFiber_expand (n : E3) (x : ValueVec) (y : AngularValue) :
    bFiber n x y = -(gammaFiber n (tangentialTerm y + potentialTerm n x y)) - x := rfl

theorem gammaFiber_add (n : E3) (x y : ValueVec) :
    gammaFiber n (x + y) = gammaFiber n x + gammaFiber n y := by
  ext s
  simp only [gammaFiber, KWShellAngularPairing.sum_apply_slot, PiLp.add_apply, PiLp.smul_apply, formAct_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib]

theorem gammaFiber_neg (n : E3) (x : ValueVec) : gammaFiber n (-x) = -gammaFiber n x := by
  ext s
  simp only [gammaFiber, KWShellAngularPairing.sum_apply_slot, PiLp.neg_apply, PiLp.smul_apply, formAct_apply, smul_eq_mul,
    mul_neg, Finset.sum_neg_distrib]

/-- `σplus`-almost every direction has strictly positive height. -/
theorem ae_pos_height : ∀ᵐ (u : sphere (0 : E3) 1) ∂σplus, 0 < (u : E3) 2 := by
  rw [σplus]
  exact (ae_restrict_mem measurableSet_Splus).mono fun u hu => hu

/-- A point of `G` in the literal core carrier is an actual `corePoint` (same value/angular pair). -/
theorem corePoint_of_corePair {x : G} (h : CorePair (J x) (A x)) :
    ∃ (v : SliceCorrection) (hv : SliceCore v) (r : ℝ) (hr : 0 < r), x = corePoint hv hr := by
  obtain ⟨v, hv, r, hr, h1, _⟩ := h
  exact ⟨v, hv, r, hr, eq_of_J_eq (by rw [J_corePoint, h1])⟩

end KWAngularCoreSymmetry

#print axioms KWAngularCoreSymmetry.gammaFiber_add
#print axioms KWAngularCoreSymmetry.ae_pos_height
#print axioms KWAngularCoreSymmetry.corePoint_of_corePair

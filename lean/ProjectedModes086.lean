/-
Packet 086 lane C: the winding-`m` mode law of the projected pair.

Two facts, and nothing else:

* `mode_pairProj086` -- the ACTUAL projected pair `pairProj084 m p` satisfies the
  frozen winding-`m` mode law `Mode084 m _ r` at EVERY positive-height unit
  direction (the pole included) and at EVERY radius `r`.  The unit and positivity
  hypotheses of `Mode084` are never used, so the statement proved is strictly
  stronger than the one recorded.
* `mode_smul_pairProj086` -- the same law survives multiplication of the pair by a
  real scalar, with `pairCore_smul_pairProj086` supplying the core admission that
  the finite-sum consumer needs alongside it.

The route is the accepted all-point covariance `KWFinal084.actual_pair_covariance084`
composed with the accepted commutation `rot070_smul081` of the literal rotation with
radial scaling; no integrability, support, regularity or energy statement is used or
concluded here.

Section 3 is a DISCRIMINATING control, not a restatement: it evaluates the winding
phase at `theta = pi/2` and shows that the winding-`2` law proved here is jointly
impossible with the winding-`0` law unless the trace vanishes identically.  A proof
that accidentally established a winding-independent law would fail it.
-/
import IntegerDerivativeData086
import IntegerFinal084
import IntegerAverage084
import Linearity085

set_option autoImplicit false

noncomputable section

namespace KWProjMode086

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084
open scoped ContDiff

/-! ## 1. The winding-`m` mode law of the projected pair. -/

/-- The all-point covariance of the projected pair, transported to the sampling
trace at an arbitrary radius `r`.  No hypothesis on `n` and none on `r`. -/
theorem X070_pairProj_cov086 (m : ℤ) (p : Pair084) (hp : PairCore084 p) (r : ℝ)
    (n : SpatialPoint) (θ : ℝ) :
    X070 (pairProj084 m p).1 (pairProj084 m p).2 r (rot070 θ n)
      = Xi084 m θ (X070 (pairProj084 m p).1 (pairProj084 m p).2 r n) := by
  have hrot : (fun i => r * rot070 θ n i) = rot070 θ (fun i => r * n i) :=
    KWProjectionConsumer081.rot070_smul081 r θ n
  have h := KWFinal084.actual_pair_covariance084 m p hp θ (fun i => r * n i)
  rw [← hrot] at h
  exact h

/-- **Target 1.**  The projected pair obeys the frozen winding-`m` mode law at every
upper unit direction, the pole included, and at every radius. -/
theorem mode_pairProj086 (m : ℤ) (p : Pair084) (hp : PairCore084 p) (r : ℝ) :
    Mode084 m (pairProj084 m p) r :=
  fun n _ _ θ => X070_pairProj_cov086 m p hp r n θ

/-! ## 2. The real-scalar multiple. -/

/-- The complexified trace of the zero pair vanishes. -/
theorem complexAt_zero086 (z : SpatialPoint) :
    complexAt070 (0 : SliceCorrection) (0 : SliceCorrection) z = 0 := by
  funext j
  simp [complexAt070, KWAngularCoreLinear.sliceCoefficient_zero]

/-- Real homogeneity of the complexified trace, from the accepted 083 linear
transport at zero second argument. -/
theorem complexAt_smul086 (a : ℝ) (v w : SliceCorrection) (z : SpatialPoint) :
    complexAt070 (a • v) (a • w) z = ((a : ℂ)) • complexAt070 v w z := by
  have h := KWPairProj083.complexAt_linear083 a v w 0 0 z
  simp only [add_zero, complexAt_zero086] at h
  exact h

/-- Real homogeneity of the sampling trace. -/
theorem X070_smul086 (a : ℝ) (q : Pair084) (r : ℝ) (x : SpatialPoint) :
    X070 (a • q).1 (a • q).2 r x = ((a : ℂ)) • X070 q.1 q.2 r x :=
  complexAt_smul086 a q.1 q.2 (fun i => r * x i)

/-- **Target 2.**  The winding-`m` mode law survives a real rescaling of the pair. -/
theorem mode_smul_pairProj086 (a : ℝ) (m : ℤ) (p : Pair084) (hp : PairCore084 p) (r : ℝ) :
    Mode084 m (a • pairProj084 m p) r := by
  intro n _hn _hpos θ
  rw [X070_smul086, X070_smul086, KWAction084.xi084_smul,
    X070_pairProj_cov086 m p hp r n θ]

/-- The core admission of the rescaled projected pair, for the finite-sum consumer. -/
theorem pairCore_smul_pairProj086 (a : ℝ) (m : ℤ) (p : Pair084) (hp : PairCore084 p) :
    PairCore084 (a • pairProj084 m p) :=
  KWFinal085.pairCore_smul085 a (KWFinal084.pairProj_core084 m p hp)

/-! ## 3. Discriminating control: the winding index is genuinely `m`. -/

/-- Evaluated phase: `Phase066 pi = -1`. -/
theorem phase066_pi086 : KWPole066.Phase066 Real.pi = -1 := Complex.exp_pi_mul_I

/-- The action annihilates the zero fibre vector. -/
theorem xi084_zero_vec086 (m : ℤ) (θ : ℝ) : Xi084 m θ (0 : Fin 24 → ℂ) = 0 := by
  have h := KWAction084.xi084_smul m θ 0 (0 : Fin 24 → ℂ)
  simpa using h

/-- **The evaluated separation.**  At `theta = pi/2` the winding-`2` and winding-`0`
actions differ by the sign `Phase066 pi = -1`, so they agree only on vectors the
winding-`0` action already kills. -/
theorem xi084_two_ne_zero086 (X : Fin 24 → ℂ)
    (hX : Xi084 (0 : ℤ) (Real.pi / 2) X ≠ 0) :
    Xi084 (2 : ℤ) (Real.pi / 2) X ≠ Xi084 (0 : ℤ) (Real.pi / 2) X := by
  intro hEq
  apply hX
  funext i
  show Xi084 (0 : ℤ) (Real.pi / 2) X i = 0
  have hpi : (((2 : ℤ) : ℝ)) * (Real.pi / 2) = Real.pi := by push_cast; ring
  have hz : (((0 : ℤ) : ℝ)) * (Real.pi / 2) = 0 := by push_cast; ring
  have hneg : Xi084 (2 : ℤ) (Real.pi / 2) X i = - Xi084 (0 : ℤ) (Real.pi / 2) X i := by
    simp only [KWAction084.xi084_apply, hpi, hz, phase066_pi086,
      KWProjectionAction081.phase_zero081]
    ring
  have hi := congrFun hEq i
  rw [hneg] at hi
  linear_combination (-1 / 2 : ℂ) * hi

/-- The winding-`0` action is injective, so the hypothesis of the separation lemma
is satisfied by EVERY nonzero fibre vector: the control below is not vacuous. -/
theorem xi084_zero_ne_zero086 (X : Fin 24 → ℂ) (hX : X ≠ 0) :
    Xi084 (0 : ℤ) (Real.pi / 2) X ≠ 0 := by
  intro h
  apply hX
  have hinv := KWAction084.xi084_inv (0 : ℤ) (Real.pi / 2) X
  rw [h, xi084_zero_vec086] at hinv
  exact hinv.symm

/-- **The evaluated non-vacuity witness.**  An explicit nonzero fibre vector on which
the winding-`2` and winding-`0` actions genuinely disagree at `theta = pi/2`. -/
theorem xi084_separation_witness086 :
    Xi084 (2 : ℤ) (Real.pi / 2) (fun _ => (1 : ℂ))
      ≠ Xi084 (0 : ℤ) (Real.pi / 2) (fun _ => (1 : ℂ)) :=
  xi084_two_ne_zero086 _ (xi084_zero_ne_zero086 _ (by
    intro h
    have hone := congrFun h (0 : Fin 24)
    simp at hone))

/-- Two distinct winding laws at the same pair force the trace to vanish. -/
theorem mode_index_discriminates086 (q : Pair084) (r : ℝ) (n : SpatialPoint)
    (hn : (∑ i, n i ^ 2) = 1) (hpos : 0 < n 2)
    (h2 : Mode084 (2 : ℤ) q r) (h0 : Mode084 (0 : ℤ) q r) :
    X070 q.1 q.2 r n = 0 := by
  have hcontra : Xi084 (2 : ℤ) (Real.pi / 2) (X070 q.1 q.2 r n)
      = Xi084 (0 : ℤ) (Real.pi / 2) (X070 q.1 q.2 r n) :=
    (h2 n hn hpos (Real.pi / 2)).symm.trans (h0 n hn hpos (Real.pi / 2))
  have hzero : Xi084 (0 : ℤ) (Real.pi / 2) (X070 q.1 q.2 r n) = 0 := by
    by_contra hne
    exact xi084_two_ne_zero086 _ hne hcontra
  have hinv := KWAction084.xi084_inv (0 : ℤ) (Real.pi / 2) (X070 q.1 q.2 r n)
  rw [hzero, xi084_zero_vec086] at hinv
  exact hinv.symm

/-- **The control.**  The winding-`2` law proved in section 1 is NOT a
winding-independent law: if the same projected pair also obeyed the winding-`0`
law, its whole sampled trace would be zero on the upper unit sphere. -/
theorem proj_two_not_mode_zero086 (p : Pair084) (hp : PairCore084 p) (r : ℝ)
    (n : SpatialPoint) (hn : (∑ i, n i ^ 2) = 1) (hpos : 0 < n 2)
    (h0 : Mode084 (0 : ℤ) (pairProj084 (2 : ℤ) p) r) :
    X070 (pairProj084 (2 : ℤ) p).1 (pairProj084 (2 : ℤ) p).2 r n = 0 :=
  mode_index_discriminates086 (pairProj084 (2 : ℤ) p) r n hn hpos
    (mode_pairProj086 (2 : ℤ) p hp r) h0

end KWProjMode086

end

#print axioms KWProjMode086.mode_pairProj086
#print axioms KWProjMode086.mode_smul_pairProj086
#print axioms KWProjMode086.pairCore_smul_pairProj086
#print axioms KWProjMode086.proj_two_not_mode_zero086
#print axioms KWProjMode086.xi084_separation_witness086

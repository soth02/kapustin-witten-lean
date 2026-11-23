/-
Packet 084 parent final join.

Items 4 and 5 of the frozen plan: the actual PAIR family at every integer winding,
its exact `±1` compatibility with the accepted 083 pairs, and the admitted finite
Fejer family with ONE support set that is uniform in the winding index `m` and in
the Fejer order `N`.

Lane A (`KWAction084`) and lane C (`KWCore084`) are imported and used directly.
Lane B's five function-level statements enter as EXPLICIT fully typed hypotheses
`hB1`-`hB5` of each theorem here; the instantiating section at the end of the file
discharges them from lane B's actual proofs.

NOTHING here is a statement about physical energy.  `pairProj_compose084` is an
ALGEBRAIC annihilation of distinct channel projectors, not energy orthogonality,
and no convergence of the Fejer family is claimed.
-/
import IntegerConsumer084
import IntegerAction084
import IntegerAverage084
import IntegerCore084
import PairProjection083

set_option autoImplicit false

noncomputable section

namespace KWFinal084

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084
open scoped ContDiff

/-! ## 0. Round trip and the zero field. -/

/-- The projected pair reassembles exactly to the projected 24-slot field. -/
theorem complexAt_pairProj084 (m : ℤ) (p : Pair084) (z : SpatialPoint) :
    KWActual070.complexAt070 (pairProj084 m p).1 (pairProj084 m p).2 z
      = P084 m (KWActual070.complexAt070 p.1 p.2) z :=
  KWProjectionConsumer081.complexAt_unpack081 _ z

theorem complexAt_pairProj_fun084 (m : ℤ) (p : Pair084) :
    KWActual070.complexAt070 (pairProj084 m p).1 (pairProj084 m p).2
      = P084 m (KWActual070.complexAt070 p.1 p.2) :=
  funext (complexAt_pairProj084 m p)

theorem sliceR_zero084 :
    KWProjectionConsumer081.sliceR081 (0 : SpatialPoint → Fin 24 → ℂ) = 0 := by
  refine Prod.ext (funext fun z => funext fun i => funext fun k => ?_)
    (funext fun z => funext fun i => funext fun k => ?_) <;> simp [KWProjectionConsumer081.sliceR081,
      KWProjectionConsumer081.unpackR081]

theorem sliceI_zero084 :
    KWProjectionConsumer081.sliceI081 (0 : SpatialPoint → Fin 24 → ℂ) = 0 := by
  refine Prod.ext (funext fun z => funext fun i => funext fun k => ?_)
    (funext fun z => funext fun i => funext fun k => ?_) <;> simp [KWProjectionConsumer081.sliceI081,
      KWProjectionConsumer081.unpackI081]

/-! ## 1. Item 4: the actual pair family. -/

/-- **Item 4a.**  The projected pair is an ORIGINAL global core (lane C). -/
theorem pairProj_core084 (m : ℤ) (p : Pair084) (h : PairCore084 p) :
    PairCore084 (pairProj084 m p) :=
  KWCore084.pairProj_core084 m p h

/-- **Item 4b.**  Real linearity at the `Pair084` level. -/
theorem pairProj_linear084
    (hB3 : ∀ (m : ℤ) (c : ℂ) (F G : SpatialPoint → Fin 24 → ℂ),
      Continuous F → Continuous G →
      P084 m (fun z => c • F z + G z) = fun z => c • P084 m F z + P084 m G z)
    (m : ℤ) (c : ℝ) (p q : Pair084) (hp : PairCore084 p) (hq : PairCore084 q) :
    pairProj084 m (c • p + q) = c • pairProj084 m p + pairProj084 m q := by
  have hFc : Continuous (KWActual070.complexAt070 p.1 p.2) :=
    KWProjectionConsumer082.continuous_complexAt082 p.1 p.2 hp.1 hp.2
  have hGc : Continuous (KWActual070.complexAt070 q.1 q.2) :=
    KWProjectionConsumer082.continuous_complexAt082 q.1 q.2 hq.1 hq.2
  have hin : KWActual070.complexAt070 (c • p + q).1 (c • p + q).2
      = fun z => ((c : ℂ)) • KWActual070.complexAt070 p.1 p.2 z
        + KWActual070.complexAt070 q.1 q.2 z :=
    funext (fun z => KWPairProj083.complexAt_linear083 c p.1 p.2 q.1 q.2 z)
  have hP : P084 m (KWActual070.complexAt070 (c • p + q).1 (c • p + q).2)
      = fun z => ((c : ℂ)) • P084 m (KWActual070.complexAt070 p.1 p.2) z
        + P084 m (KWActual070.complexAt070 q.1 q.2) z := by
    rw [hin]; exact hB3 m (c : ℂ) _ _ hFc hGc
  refine Prod.ext ?_ ?_
  · show KWProjectionConsumer081.sliceR081
        (P084 m (KWActual070.complexAt070 (c • p + q).1 (c • p + q).2)) = _
    rw [hP]
    exact KWPairProj083.sliceR_linear083 c (P084 m (KWActual070.complexAt070 p.1 p.2))
      (P084 m (KWActual070.complexAt070 q.1 q.2))
  · show KWProjectionConsumer081.sliceI081
        (P084 m (KWActual070.complexAt070 (c • p + q).1 (c • p + q).2)) = _
    rw [hP]
    exact KWPairProj083.sliceI_linear083 c (P084 m (KWActual070.complexAt070 p.1 p.2))
      (P084 m (KWActual070.complexAt070 q.1 q.2))

/-- **Item 4c.**  Global covariance of the projected pair at EVERY spatial point. -/
theorem pairProj_covariance084
    (hB2 : ∀ (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ), Continuous F → ∀ (θ : ℝ) (z : SpatialPoint),
      P084 m F (KWActual070.rot070 θ z) = Xi084 m θ (P084 m F z))
    (m : ℤ) (p : Pair084) (h : PairCore084 p) (θ : ℝ) (z : SpatialPoint) :
    KWActual070.complexAt070 (pairProj084 m p).1 (pairProj084 m p).2 (KWActual070.rot070 θ z)
      = Xi084 m θ (KWActual070.complexAt070 (pairProj084 m p).1 (pairProj084 m p).2 z) := by
  have hFc : Continuous (KWActual070.complexAt070 p.1 p.2) :=
    KWProjectionConsumer082.continuous_complexAt082 p.1 p.2 h.1 h.2
  rw [complexAt_pairProj084, complexAt_pairProj084]
  exact hB2 m _ hFc θ z

/-- **Item 4d.**  Channel annihilation: distinct windings kill each other, equal
windings are idempotent.  This is ALGEBRA, not energy orthogonality. -/
theorem pairProj_compose084
    (hB4 : ∀ (m n : ℤ) (F : SpatialPoint → Fin 24 → ℂ), Continuous F →
      P084 m (P084 n F) = if m = n then P084 n F else 0)
    (m n : ℤ) (p : Pair084) (h : PairCore084 p) :
    pairProj084 m (pairProj084 n p) = if m = n then pairProj084 n p else 0 := by
  have hcore : PairCore084 (pairProj084 n p) := KWCore084.pairProj_core084 n p h
  have hFc : Continuous (KWActual070.complexAt070 p.1 p.2) :=
    KWProjectionConsumer082.continuous_complexAt082 p.1 p.2 h.1 h.2
  have hstep : P084 m (KWActual070.complexAt070 (pairProj084 n p).1 (pairProj084 n p).2)
      = if m = n then P084 n (KWActual070.complexAt070 p.1 p.2) else 0 := by
    rw [complexAt_pairProj_fun084]
    exact hB4 m n _ hFc
  by_cases hmn : m = n
  · rw [if_pos hmn]
    refine Prod.ext ?_ ?_
    · show KWProjectionConsumer081.sliceR081
          (P084 m (KWActual070.complexAt070 (pairProj084 n p).1 (pairProj084 n p).2)) = _
      rw [hstep, if_pos hmn]; rfl
    · show KWProjectionConsumer081.sliceI081
          (P084 m (KWActual070.complexAt070 (pairProj084 n p).1 (pairProj084 n p).2)) = _
      rw [hstep, if_pos hmn]; rfl
  · rw [if_neg hmn]
    refine Prod.ext ?_ ?_
    · show KWProjectionConsumer081.sliceR081
          (P084 m (KWActual070.complexAt070 (pairProj084 n p).1 (pairProj084 n p).2)) = _
      rw [hstep, if_neg hmn, sliceR_zero084]; rfl
    · show KWProjectionConsumer081.sliceI081
          (P084 m (KWActual070.complexAt070 (pairProj084 n p).1 (pairProj084 n p).2)) = _
      rw [hstep, if_neg hmn, sliceI_zero084]; rfl

/-- **Item 4e.**  The fixed-radius retraction at winding `m`. -/
theorem pairProj_retract084
    (hB5 : ∀ (m : ℤ) (p : Pair084) (r : ℝ), Mode084 m p r →
      ∀ n : SpatialPoint, (∑ i, n i ^ 2) = 1 → 0 < n 2 →
        X070 (pairProj084 m p).1 (pairProj084 m p).2 r n = X070 p.1 p.2 r n)
    (m : ℤ) (p : Pair084) (r : ℝ) (hm : Mode084 m p r)
    (n : SpatialPoint) (hn : (∑ i, n i ^ 2) = 1) (hpos : 0 < n 2) :
    X070 (pairProj084 m p).1 (pairProj084 m p).2 r n = X070 p.1 p.2 r n :=
  hB5 m p r hm n hn hpos

/-- **Item 4f, positive.**  Exact compatibility with the accepted 083 `plusPair083`. -/
theorem pairProj_one_eq084 (p : Pair084) : pairProj084 1 p = KWOpposite083.plusPair083 p :=
  KWConsumer084.pairProj_one084 p

/-- **Item 4f, negative.**  Exact compatibility with the accepted 083 `minusPair083`,
via honest conjugation through the integral and the unpacking. -/
theorem pairProj_negOne_eq084
    (hB1 : ∀ (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ), Continuous F → ∀ z : SpatialPoint,
      IntervalIntegrable (fun θ : ℝ => Xi084 m (-θ) (F (KWActual070.rot070 θ z)))
        MeasureTheory.volume 0 (2 * Real.pi))
    (p : Pair084) (h : PairCore084 p) :
    pairProj084 (-1) p = KWOpposite083.minusPair083 p :=
  KWConsumer084.pairProj_negOne084 p
    (hB1 (-1) _ (KWProjectionConsumer082.continuous_complexAt082 p.1 p.2 h.1 h.2))

/-! ## 2. Item 5: the admitted finite Fejer family. -/

/-- The joint admission predicate: an actual core whose carrier is inside `K`. -/
def Admitted084 (K : Set SpatialPoint) (v : SliceCorrection) : Prop :=
  SliceCore v ∧ tsupport (sliceValue v) ⊆ K

theorem admitted_zero084 (K : Set SpatialPoint) : Admitted084 K 0 := by
  refine ⟨KWAngularCoreLinear.sliceCore_zero, ?_⟩
  rw [KWAngularCoreLinear.sliceValue_zero]
  simp [tsupport]

theorem admitted_add084 {K : Set SpatialPoint} {v w : SliceCorrection}
    (hv : Admitted084 K v) (hw : Admitted084 K w) : Admitted084 K (v + w) := by
  refine ⟨KWAngularCoreLinear.sliceCore_add hv.1 hw.1, ?_⟩
  rw [KWAngularCoreLinear.sliceValue_add]
  exact tsupport_add.trans (Set.union_subset hv.2 hw.2)

theorem admitted_smul084 {K : Set SpatialPoint} (c : ℝ) {v : SliceCorrection}
    (hv : Admitted084 K v) : Admitted084 K (c • v) := by
  refine ⟨KWAngularCoreLinear.sliceCore_smul c hv.1, ?_⟩
  rw [KWAngularCoreLinear.sliceValue_smul]
  refine le_trans ?_ hv.2
  apply closure_mono
  intro z hz hzero
  exact hz (by simp [Pi.smul_apply, hzero])

/-- Each summand of the Fejer family is admitted into the SAME carrier `K084 p`. -/
theorem admitted_summandR084 (m : ℤ) (N : ℕ) (p : Pair084) (h : PairCore084 p) :
    Admitted084 (K084 p) ((1 - |(m : ℝ)| / ((N : ℝ) + 1)) • (pairProj084 m p).1) :=
  admitted_smul084 _ ⟨(KWCore084.pairProj_core084 m p h).1, KWCore084.supportR084 m p h⟩

theorem admitted_summandI084 (m : ℤ) (N : ℕ) (p : Pair084) (h : PairCore084 p) :
    Admitted084 (K084 p) ((1 - |(m : ℝ)| / ((N : ℝ) + 1)) • (pairProj084 m p).2) :=
  admitted_smul084 _ ⟨(KWCore084.pairProj_core084 m p h).2, KWCore084.supportI084 m p h⟩

theorem fejer_fst084 (N : ℕ) (p : Pair084) :
    (Fejer084 N p).1 = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (1 - |(m : ℝ)| / ((N : ℝ) + 1)) • (pairProj084 m p).1 := by
  simp only [Fejer084, Prod.fst_sum, Prod.smul_fst]

theorem fejer_snd084 (N : ℕ) (p : Pair084) :
    (Fejer084 N p).2 = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (1 - |(m : ℝ)| / ((N : ℝ) + 1)) • (pairProj084 m p).2 := by
  simp only [Fejer084, Prod.snd_sum, Prod.smul_snd]

/-- **Item 5a/5b.**  For every order `N` the Fejer pair is an ORIGINAL global core and
both of its components are carried by the SAME compact set `K084 p`. -/
theorem fejer_admitted084 (N : ℕ) (p : Pair084) (h : PairCore084 p) :
    Admitted084 (K084 p) (Fejer084 N p).1 ∧ Admitted084 (K084 p) (Fejer084 N p).2 := by
  constructor
  · rw [fejer_fst084]
    exact Finset.sum_induction _ (Admitted084 (K084 p)) (fun _ _ ha hb => admitted_add084 ha hb)
      (admitted_zero084 _) (fun m _ => admitted_summandR084 m N p h)
  · rw [fejer_snd084]
    exact Finset.sum_induction _ (Admitted084 (K084 p)) (fun _ _ ha hb => admitted_add084 ha hb)
      (admitted_zero084 _) (fun m _ => admitted_summandI084 m N p h)

theorem fejer_core084 (N : ℕ) (p : Pair084) (h : PairCore084 p) :
    PairCore084 (Fejer084 N p) :=
  ⟨(fejer_admitted084 N p h).1.1, (fejer_admitted084 N p h).2.1⟩

theorem fejer_supportR084 (N : ℕ) (p : Pair084) (h : PairCore084 p) :
    tsupport (sliceValue (Fejer084 N p).1) ⊆ K084 p :=
  (fejer_admitted084 N p h).1.2

theorem fejer_supportI084 (N : ℕ) (p : Pair084) (h : PairCore084 p) :
    tsupport (sliceValue (Fejer084 N p).2) ⊆ K084 p :=
  (fejer_admitted084 N p h).2.2

/-- Real-weighted finite sums pass through the actual complexification. -/
theorem complexAt_sum084 (s : Finset ℤ) (w : ℤ → ℝ) (f : ℤ → Pair084) (z : SpatialPoint) :
    KWActual070.complexAt070 (∑ m ∈ s, w m • (f m).1) (∑ m ∈ s, w m • (f m).2) z
      = ∑ m ∈ s, ((w m : ℂ)) • KWActual070.complexAt070 (f m).1 (f m).2 z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      funext j
      simp [KWActual070.complexAt070, KWAngularCoreLinear.sliceCoefficient_zero]
  | insert m s hms ih =>
      rw [Finset.sum_insert hms, Finset.sum_insert hms, Finset.sum_insert hms, ← ih]
      exact KWPairProj083.complexAt_linear083 (w m) (f m).1 (f m).2
        (∑ k ∈ s, w k • (f k).1) (∑ k ∈ s, w k • (f k).2) z

/-- **Item 5c.**  The actual `complexAt070` finite-sum identity with the displayed
triangular weights and the frozen `P084`. -/
theorem complexAt_fejer084 (N : ℕ) (p : Pair084) (z : SpatialPoint) :
    KWActual070.complexAt070 (Fejer084 N p).1 (Fejer084 N p).2 z
      = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (((1 - |(m : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ)) •
            P084 m (KWActual070.complexAt070 p.1 p.2) z := by
  rw [fejer_fst084, fejer_snd084,
    complexAt_sum084 _ (fun m => 1 - |(m : ℝ)| / ((N : ℝ) + 1)) (fun m => pairProj084 m p) z]
  exact Finset.sum_congr rfl (fun m _ => by rw [complexAt_pairProj084])

/-! ## 3. Honest scope statement.

`pairProj_compose084` is an algebraic identity between projected pairs.  It is NOT a
statement that the physical energies of distinct channels add, and the Fejer family
above carries NO convergence claim: the family is finite for each `N` and its uniform
carrier `K084 p` does not by itself give an energy limit. -/

/-! ## 4. Discharging every lane hypothesis from the actual lane proofs. -/

theorem hB1084 : ∀ (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ), Continuous F → ∀ z : SpatialPoint,
    IntervalIntegrable (fun θ : ℝ => Xi084 m (-θ) (F (KWActual070.rot070 θ z)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
  fun m F hF z => KWAverage084.orbit_integrable084 m F hF z

theorem hB2084 : ∀ (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ), Continuous F →
    ∀ (θ : ℝ) (z : SpatialPoint), P084 m F (KWActual070.rot070 θ z) = Xi084 m θ (P084 m F z) :=
  fun m F hF θ z =>
    KWAverage084.covariance084 KWAction084.xi084_add KWAction084.xi084_periodic m F hF z θ

theorem hB3084 : ∀ (m : ℤ) (c : ℂ) (F G : SpatialPoint → Fin 24 → ℂ),
    Continuous F → Continuous G →
    P084 m (fun z => c • F z + G z) = fun z => c • P084 m F z + P084 m G z :=
  fun m c F G hF hG => KWAverage084.linear084 KWAction084.xi084_complex_linear m c F G hF hG

theorem hB4084 : ∀ (m n : ℤ) (F : SpatialPoint → Fin 24 → ℂ), Continuous F →
    P084 m (P084 n F) = if m = n then P084 n F else 0 :=
  fun m n F hF => KWAverage084.compose084 KWAction084.xi084_add KWAction084.xi084_periodic
    KWAction084.character_integral084 m n F hF

theorem hB5084 : ∀ (m : ℤ) (p : Pair084) (r : ℝ), Mode084 m p r →
    ∀ n : SpatialPoint, (∑ i, n i ^ 2) = 1 → 0 < n 2 →
      X070 (pairProj084 m p).1 (pairProj084 m p).2 r n = X070 p.1 p.2 r n :=
  fun m p r hm => KWAverage084.retract084 KWAction084.xi084_add KWAction084.xi084_zero m p r hm

/-! ### The five UNCONDITIONAL item-4 theorems. -/

theorem actual_pair_linear084 (m : ℤ) (c : ℝ) (p q : Pair084)
    (hp : PairCore084 p) (hq : PairCore084 q) :
    pairProj084 m (c • p + q) = c • pairProj084 m p + pairProj084 m q :=
  pairProj_linear084 hB3084 m c p q hp hq

theorem actual_pair_covariance084 (m : ℤ) (p : Pair084) (h : PairCore084 p)
    (θ : ℝ) (z : SpatialPoint) :
    KWActual070.complexAt070 (pairProj084 m p).1 (pairProj084 m p).2 (KWActual070.rot070 θ z)
      = Xi084 m θ (KWActual070.complexAt070 (pairProj084 m p).1 (pairProj084 m p).2 z) :=
  pairProj_covariance084 hB2084 m p h θ z

theorem actual_pair_compose084 (m n : ℤ) (p : Pair084) (h : PairCore084 p) :
    pairProj084 m (pairProj084 n p) = if m = n then pairProj084 n p else 0 :=
  pairProj_compose084 hB4084 m n p h

theorem actual_pair_retract084 (m : ℤ) (p : Pair084) (r : ℝ) (hm : Mode084 m p r)
    (n : SpatialPoint) (hn : (∑ i, n i ^ 2) = 1) (hpos : 0 < n 2) :
    X070 (pairProj084 m p).1 (pairProj084 m p).2 r n = X070 p.1 p.2 r n :=
  pairProj_retract084 hB5084 m p r hm n hn hpos

theorem actual_pair_negOne084 (p : Pair084) (h : PairCore084 p) :
    pairProj084 (-1) p = KWOpposite083.minusPair083 p :=
  pairProj_negOne_eq084 hB1084 p h

/-- **The packet-084 integer-indexed actual-core projector package**, all five clauses
of item 4 together, with every supplier hypothesis discharged. -/
theorem integer_pair_package084 (m n : ℤ) (c : ℝ) (p q : Pair084)
    (hp : PairCore084 p) (hq : PairCore084 q) :
    PairCore084 (pairProj084 m p)
    ∧ pairProj084 m (c • p + q) = c • pairProj084 m p + pairProj084 m q
    ∧ (∀ (θ : ℝ) (z : SpatialPoint),
        KWActual070.complexAt070 (pairProj084 m p).1 (pairProj084 m p).2 (KWActual070.rot070 θ z)
          = Xi084 m θ (KWActual070.complexAt070 (pairProj084 m p).1 (pairProj084 m p).2 z))
    ∧ pairProj084 m (pairProj084 n p) = (if m = n then pairProj084 n p else 0)
    ∧ pairProj084 1 p = KWOpposite083.plusPair083 p
    ∧ pairProj084 (-1) p = KWOpposite083.minusPair083 p :=
  ⟨pairProj_core084 m p hp, actual_pair_linear084 m c p q hp hq,
   fun θ z => actual_pair_covariance084 m p hp θ z, actual_pair_compose084 m n p hp,
   pairProj_one_eq084 p, actual_pair_negOne084 p hp⟩

/-- **The packet-084 finite Fejer admission**, item 5 together: an original core, ONE
compact carrier independent of `m` and `N`, and the exact weighted `P084` sum.
No convergence, no energy additivity, no all-core sign is claimed. -/
theorem integer_fejer_package084 (N : ℕ) (p : Pair084) (h : PairCore084 p) :
    PairCore084 (Fejer084 N p)
    ∧ tsupport (sliceValue (Fejer084 N p).1) ⊆ K084 p
    ∧ tsupport (sliceValue (Fejer084 N p).2) ⊆ K084 p
    ∧ IsCompact (K084 p) ∧ K084 p ⊆ spatialH
    ∧ (∀ z : SpatialPoint,
        KWActual070.complexAt070 (Fejer084 N p).1 (Fejer084 N p).2 z
          = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (((1 - |(m : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ)) •
                P084 m (KWActual070.complexAt070 p.1 p.2) z) :=
  ⟨fejer_core084 N p h, fejer_supportR084 N p h, fejer_supportI084 N p h,
   KWCore084.isCompact_K084 p h, KWCore084.K084_subset_spatialH p h,
   fun z => complexAt_fejer084 N p z⟩


end KWFinal084

import OppositeData083
import ProjectionConsumer082
import NonzeroModeOne080
import FixedSlot080
import PhysicalProfile079
import ActualModeOne070

/-! # Packet 083, parent consumer: the actual opposite selector and its physical sign

Items 4 and 5 of the 083 target.  Every lane obligation appears as an EXPLICIT hypothesis
(`hA1`, `hA2`, `hA3`, `hB1`, `hB2`, `hC1`, `hC2`) whose statement is exactly the lane
deliverable; `OppositeFinal083` discharges them from the compiled lane modules.  Nothing
here assumes a sign, an admission, an integrability or a normalisation premise beyond those. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWOppositeConsumer083

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070
open KWOpposite083
open scoped ContDiff

/-! ## 0.  Parent-local algebra of the conjugation `tau083` / `C083`. -/

theorem C083_C083 (X : Fin 24 → ℂ) : C083 (C083 X) = X := by
  funext i; simp [C083]

theorem tau_tau083 (p : Pair083) : tau083 (tau083 p) = p := by
  simp [tau083]

theorem tau_smul_add083 (c : ℝ) (p q : Pair083) :
    tau083 (c • p + q) = c • tau083 p + tau083 q := by
  simp only [tau083, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_neg, neg_add]
  exact ⟨trivial, trivial⟩

/-- `minusPair083` is literally `tau083` of the accepted projection of `tau083`. -/
theorem minusPair_eq083 (p : Pair083) :
    minusPair083 p = tau083 (plusPair083 (tau083 p)) := rfl

/-! ## 1.  Item 4: the constructed opposite selector. -/

/-- **Item 4a.**  The constructed pair has the ORIGINAL global core. -/
theorem minus_core083 (hB1 : ∀ q : Pair083, PairCore083 q → PairCore083 (tau083 q))
    (p : Pair083) (h : PairCore083 p) : PairCore083 (minusPair083 p) := by
  have h1 : PairCore083 (tau083 p) := hB1 p h
  have h2 : PairCore083 (plusPair083 (tau083 p)) :=
    KWProjectionConsumer082.projected_core082 (tau083 p).1 (tau083 p).2 h1.1 h1.2
  exact hB1 _ h2

/-- **Item 4b.**  The literal `XiMinus083` covariance of the constructed pair at EVERY
spatial point and every real angle.  No unit-sphere or positive-height restriction. -/
theorem minus_covariance083
    (hA1 : ∀ (θ : ℝ) (X : Fin 24 → ℂ), C083 (KWPole066.Xi066 θ (C083 X)) = XiMinus083 θ X)
    (hA2 : ∀ (q : Pair083) (z : SpatialPoint),
      complexAt070 (tau083 q).1 (tau083 q).2 z = C083 (complexAt070 q.1 q.2 z))
    (hB1 : ∀ q : Pair083, PairCore083 q → PairCore083 (tau083 q))
    (p : Pair083) (h : PairCore083 p) (z : SpatialPoint) (θ : ℝ) :
    complexAt070 (minusPair083 p).1 (minusPair083 p).2 (rot070 θ z)
      = XiMinus083 θ (complexAt070 (minusPair083 p).1 (minusPair083 p).2 z) := by
  have hc : PairCore083 (tau083 p) := hB1 p h
  set q : Pair083 := plusPair083 (tau083 p) with hq
  have hstep : ∀ w : SpatialPoint,
      complexAt070 (minusPair083 p).1 (minusPair083 p).2 w
        = C083 (KWProjection082.P082 (complexAt070 (tau083 p).1 (tau083 p).2) w) := by
    intro w
    rw [minusPair_eq083, hA2 q w]
    exact congrArg C083
      (KWProjectionConsumer082.complexAt_projected082 (tau083 p).1 (tau083 p).2 w)
  rw [hstep, hstep]
  rw [KWProjectionConsumer082.projected_covariance082 (tau083 p).1 (tau083 p).2 hc.1 hc.2 z θ]
  rw [← hA1 θ (C083 (KWProjection082.P082 (complexAt070 (tau083 p).1 (tau083 p).2) z))]
  rw [C083_C083]

/-- The literal sampling identity for `tau083`: conjugation at the sampled point. -/
theorem X070_tau083
    (hA2 : ∀ (q : Pair083) (z : SpatialPoint),
      complexAt070 (tau083 q).1 (tau083 q).2 z = C083 (complexAt070 q.1 q.2 z))
    (p : Pair083) (r : ℝ) (n : SpatialPoint) :
    X070 (tau083 p).1 (tau083 p).2 r n = C083 (X070 p.1 p.2 r n) :=
  hA2 p (fun i => r * n i)

/-- **Item 4c.**  The opposite mode law holds at EVERY positive radius (indeed at every
real radius), with only the two input core proofs. -/
theorem minus_mode083
    (hA3 : ∀ (q : Pair083) (r : ℝ),
      ModeMinus083 q r ↔ ModeOneTrace070 (tau083 q).1 (tau083 q).2 r)
    (hB1 : ∀ q : Pair083, PairCore083 q → PairCore083 (tau083 q))
    (p : Pair083) (h : PairCore083 p) (r : ℝ) : ModeMinus083 (minusPair083 p) r := by
  have hc : PairCore083 (tau083 p) := hB1 p h
  refine (hA3 (minusPair083 p) r).mpr ?_
  have hinv : tau083 (minusPair083 p) = plusPair083 (tau083 p) := by
    rw [minusPair_eq083, tau_tau083]
  rw [hinv]
  exact KWProjectionConsumer082.projected_mode082 (tau083 p).1 (tau083 p).2 hc.1 hc.2 r

/-- **Item 4d.**  The fixed-radius retraction.  If the INPUT already obeys the opposite mode
law at the single radius `r`, the constructed selector returns the input trace on every
upper unit direction.  No global mode-law strengthening is used. -/
theorem minus_retract083
    (hA2 : ∀ (q : Pair083) (z : SpatialPoint),
      complexAt070 (tau083 q).1 (tau083 q).2 z = C083 (complexAt070 q.1 q.2 z))
    (hA3 : ∀ (q : Pair083) (r : ℝ),
      ModeMinus083 q r ↔ ModeOneTrace070 (tau083 q).1 (tau083 q).2 r)
    (p : Pair083) (r : ℝ) (hm : ModeMinus083 p r)
    (n : SpatialPoint) (hn : (∑ i, n i ^ 2) = 1) (hpos : 0 < n 2) :
    X070 (minusPair083 p).1 (minusPair083 p).2 r n = X070 p.1 p.2 r n := by
  have hm' : ModeOneTrace070 (tau083 p).1 (tau083 p).2 r := (hA3 p r).mp hm
  have h1 : X070 (minusPair083 p).1 (minusPair083 p).2 r n
      = C083 (X070 (plusPair083 (tau083 p)).1 (plusPair083 (tau083 p)).2 r n) := by
    rw [minusPair_eq083]; exact X070_tau083 hA2 _ r n
  have h2 : X070 (plusPair083 (tau083 p)).1 (plusPair083 (tau083 p)).2 r n
      = X070 (tau083 p).1 (tau083 p).2 r n :=
    KWProjectionConsumer082.projected_retract082 (tau083 p).1 (tau083 p).2 r hm' n hn hpos
  rw [h1, h2, X070_tau083 hA2 p r n, C083_C083]

/-- **Item 4e.**  Real linearity of the constructed selector, as an equality of actual pairs. -/
theorem minusPair_linear083
    (hB1 : ∀ q : Pair083, PairCore083 q → PairCore083 (tau083 q))
    (hC1 : ∀ (c : ℝ) (u v : Pair083), PairCore083 u → PairCore083 v →
      plusPair083 (c • u + v) = c • plusPair083 u + plusPair083 v)
    (c : ℝ) (p q : Pair083) (hp : PairCore083 p) (hq : PairCore083 q) :
    minusPair083 (c • p + q) = c • minusPair083 p + minusPair083 q := by
  rw [minusPair_eq083, minusPair_eq083, minusPair_eq083, tau_smul_add083,
    hC1 c (tau083 p) (tau083 q) (hB1 p hp) (hB1 q hq), tau_smul_add083]

/-- **Item 4f.**  Idempotence of the constructed selector, as an equality of actual pairs. -/
theorem minusPair_idempotent083
    (hB1 : ∀ q : Pair083, PairCore083 q → PairCore083 (tau083 q))
    (hC2 : ∀ u : Pair083, PairCore083 u → plusPair083 (plusPair083 u) = plusPair083 u)
    (p : Pair083) (h : PairCore083 p) :
    minusPair083 (minusPair083 p) = minusPair083 p := by
  rw [minusPair_eq083 (minusPair083 p), minusPair_eq083 p, tau_tau083,
    hC2 (tau083 p) (hB1 p h)]

/-! ## 2.  Item 5: the physical sign. -/

/-- The accepted positive-sector physical sign, restated for an arbitrary core pair:
079 physical/profile identity followed by the accepted 070 improper-energy sign. -/
theorem physical_nonneg_of_mode083 (vR vI : SliceCorrection)
    (hR : SliceCore vR) (hI : SliceCore vI) (r : ℝ) (hr : 0 < r)
    (hm : ModeOneTrace070 vR vI r) :
    0 ≤ KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hR hr)
      + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hI hr) := by
  rw [KWPhysical079.physical_profile_energy079 vR vI hR hI r hr hm]
  exact mul_nonneg (by positivity)
    (KWActualModeOne070.actual_mode_one_improper_energy070 vR vI hR hI r hr hm).2.1

/-- **Item 5a.**  The physical sign on the OPPOSITE sector: every original core pair that
obeys the literal opposite law at a positive physical radius has nonnegative physical
angular energy sum, at its own core points and its own radius. -/
theorem physical_nonneg_minus083
    (hA3 : ∀ (q : Pair083) (r : ℝ),
      ModeMinus083 q r ↔ ModeOneTrace070 (tau083 q).1 (tau083 q).2 r)
    (hB1 : ∀ q : Pair083, PairCore083 q → PairCore083 (tau083 q))
    (hB2 : ∀ (q : Pair083) (hR : SliceCore q.1) (hI : SliceCore q.2)
      (hR' : SliceCore (tau083 q).1) (hI' : SliceCore (tau083 q).2) (r : ℝ) (hr : 0 < r),
      KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hR' hr)
        + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hI' hr)
      = KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hR hr)
        + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hI hr))
    (p : Pair083) (hR : SliceCore p.1) (hI : SliceCore p.2) (r : ℝ) (hr : 0 < r)
    (hm : ModeMinus083 p r) :
    0 ≤ KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hR hr)
      + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hI hr) := by
  have hc : PairCore083 (tau083 p) := hB1 p ⟨hR, hI⟩
  have hm' : ModeOneTrace070 (tau083 p).1 (tau083 p).2 r := (hA3 p r).mp hm
  have hpos := physical_nonneg_of_mode083 (tau083 p).1 (tau083 p).2 hc.1 hc.2 r hr hm'
  rwa [hB2 p hR hI hc.1 hc.2 r hr] at hpos

/-- **Item 5b.**  The selector's own output: for EVERY original core pair, the constructed
opposite pair has nonnegative physical angular energy sum at every positive radius. -/
theorem projected_physical_nonneg_minus083
    (hA3 : ∀ (q : Pair083) (r : ℝ),
      ModeMinus083 q r ↔ ModeOneTrace070 (tau083 q).1 (tau083 q).2 r)
    (hB1 : ∀ q : Pair083, PairCore083 q → PairCore083 (tau083 q))
    (hB2 : ∀ (q : Pair083) (hR : SliceCore q.1) (hI : SliceCore q.2)
      (hR' : SliceCore (tau083 q).1) (hI' : SliceCore (tau083 q).2) (r : ℝ) (hr : 0 < r),
      KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hR' hr)
        + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hI' hr)
      = KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hR hr)
        + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hI hr))
    (p : Pair083) (h : PairCore083 p) (r : ℝ) (hr : 0 < r) :
    0 ≤ KWAngularCoreEnergy.Q
          (KWAngularClosedGraph.corePoint (minus_core083 hB1 p h).1 hr)
      + KWAngularCoreEnergy.Q
          (KWAngularClosedGraph.corePoint (minus_core083 hB1 p h).2 hr) :=
  physical_nonneg_minus083 hA3 hB1 hB2 (minusPair083 p)
    (minus_core083 hB1 p h).1 (minus_core083 hB1 p h).2 r hr
    (minus_mode083 hA3 hB1 p h r)

/-! ## 3.  The conjugated accepted-080 witness and the quarter-turn sign fixture. -/

/-- The accepted 080 witness pair. -/
def w080 : Pair083 := (KWNonzero080.wR080, KWNonzero080.wI080)

theorem w080_core : PairCore083 w080 :=
  ⟨KWNonzero080.sliceCore_wR080, KWNonzero080.sliceCore_wI080⟩

/-- The CONJUGATE of the accepted 080 pair obeys the literal opposite law at radius one. -/
theorem tau_w080_modeMinus
    (hA3 : ∀ (q : Pair083) (r : ℝ),
      ModeMinus083 q r ↔ ModeOneTrace070 (tau083 q).1 (tau083 q).2 r) :
    ModeMinus083 (tau083 w080) (1 : ℝ) := by
  refine (hA3 (tau083 w080) 1).mpr ?_
  rw [tau_tau083]
  exact KWNonzero080.modeOne_wR_wI080

/-- The 080 fibre at the sampled meridian point is the slot-3 vector with amplitude `4/5`. -/
theorem witness_fibre083 :
    X070 KWNonzero080.wR080 KWNonzero080.wI080 (1 : ℝ) (meridian070 (3 / 5 : ℝ))
      = KWSlot080.e3080 (4 / 5 : ℂ) := by
  have hv : X070 KWNonzero080.wR080 KWNonzero080.wI080 (1 : ℝ)
      (meridian070 (3 / 5 : ℝ)) (3 : Fin 24) = (4 / 5 : ℂ) :=
    KWNonzero080.traceProfile_value080
  rw [KWNonzero080.X070_one080, KWNonzero080.complexAt_wR_wI080] at hv ⊢
  rw [KWSlot080.e3080_three] at hv
  rw [hv]

/-- **Item 5c, first half.**  The opposite selector applied to the CONJUGATE of the accepted
080 pair still has slot-3 meridian value `4/5` at height `3/5` and radius one:  the selected
opposite sector is not the zero field. -/
theorem minus_witness083
    (hA2 : ∀ (q : Pair083) (z : SpatialPoint),
      complexAt070 (tau083 q).1 (tau083 q).2 z = C083 (complexAt070 q.1 q.2 z))
    (hA3 : ∀ (q : Pair083) (r : ℝ),
      ModeMinus083 q r ↔ ModeOneTrace070 (tau083 q).1 (tau083 q).2 r) :
    traceProfile070 (minusPair083 (tau083 w080)).1 (minusPair083 (tau083 w080)).2
        (1 : ℝ) (3 / 5) (3 : Fin 24) = (4 / 5 : ℂ) := by
  have hret := minus_retract083 hA2 hA3 (tau083 w080) (1 : ℝ)
    (tau_w080_modeMinus hA3) (meridian070 (3 / 5 : ℝ))
    KWProjectionConsumer082.meridian_unit082.1 KWProjectionConsumer082.meridian_unit082.2
  have h3 := congrFun hret (3 : Fin 24)
  rw [traceProfile070, h3, X070_tau083 hA2 w080 (1 : ℝ) (meridian070 (3 / 5 : ℝ))]
  show star (X070 KWNonzero080.wR080 KWNonzero080.wI080 (1 : ℝ)
      (meridian070 (3 / 5 : ℝ)) (3 : Fin 24)) = (4 / 5 : ℂ)
  rw [witness_fibre083, KWSlot080.e3080_three]
  simp

/-- **Item 5c, second half: the discriminating quarter-turn value.**  Predicted BEFORE the
run: the opposite selector's amplitude at a quarter turn is `-(4/5) * I`, whereas the
positive sector 080 fixture gives `+(4/5) * I`.  This distinguishes the intended reversal of
the SCALAR phase from an (incorrect) reversal of the whole frame action. -/
theorem minus_quarter_turn083
    (hA1 : ∀ (θ : ℝ) (X : Fin 24 → ℂ), C083 (KWPole066.Xi066 θ (C083 X)) = XiMinus083 θ X)
    (hA2 : ∀ (q : Pair083) (z : SpatialPoint),
      complexAt070 (tau083 q).1 (tau083 q).2 z = C083 (complexAt070 q.1 q.2 z))
    (hA3 : ∀ (q : Pair083) (r : ℝ),
      ModeMinus083 q r ↔ ModeOneTrace070 (tau083 q).1 (tau083 q).2 r)
    (hB1 : ∀ q : Pair083, PairCore083 q → PairCore083 (tau083 q)) :
    X070 (minusPair083 (tau083 w080)).1 (minusPair083 (tau083 w080)).2 (1 : ℝ)
        (rot070 (Real.pi / 2) (meridian070 (3 / 5 : ℝ))) (3 : Fin 24)
      = -((4 / 5 : ℂ) * Complex.I) := by
  have hcore : PairCore083 (tau083 w080) := hB1 w080 w080_core
  have hmode : ModeMinus083 (minusPair083 (tau083 w080)) (1 : ℝ) :=
    minus_mode083 hA3 hB1 (tau083 w080) hcore (1 : ℝ)
  have hlaw := hmode (meridian070 (3 / 5 : ℝ))
    KWProjectionConsumer082.meridian_unit082.1 KWProjectionConsumer082.meridian_unit082.2
    (Real.pi / 2)
  have hret := minus_retract083 hA2 hA3 (tau083 w080) (1 : ℝ)
    (tau_w080_modeMinus hA3) (meridian070 (3 / 5 : ℝ))
    KWProjectionConsumer082.meridian_unit082.1 KWProjectionConsumer082.meridian_unit082.2
  have hfib : X070 (minusPair083 (tau083 w080)).1 (minusPair083 (tau083 w080)).2 (1 : ℝ)
      (meridian070 (3 / 5 : ℝ)) = C083 (KWSlot080.e3080 (4 / 5 : ℂ)) := by
    rw [hret, X070_tau083 hA2 w080 (1 : ℝ) (meridian070 (3 / 5 : ℝ))]
    exact congrArg C083 witness_fibre083
  rw [congrFun hlaw (3 : Fin 24), hfib, ← hA1 (Real.pi / 2) (C083 (KWSlot080.e3080 (4 / 5 : ℂ))),
    C083_C083]
  show star (KWPole066.Xi066 (Real.pi / 2) (KWSlot080.e3080 (4 / 5 : ℂ)) (3 : Fin 24))
      = -((4 / 5 : ℂ) * Complex.I)
  rw [KWSlot080.Xi066_e3080_quarter]
  simp [Complex.ext_iff]

end KWOppositeConsumer083

end

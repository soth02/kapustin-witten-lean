import OppositeData083
import EnergyInterface
import CClosedGraphInterface
import CoreFixedRadiusLinear

/-! # Packet 083, lane B: the opposite-winding selector preserves cores and the actual energy

Two facts about the frozen `KWOpposite083.tau083 p = (p.1, -p.2)`.

* `tau_core083`: the pair-core predicate survives, because the accepted `sliceCore_smul (-1)`
  gives `SliceCore ((-1 : ℝ) • v)` and `neg_one_smul` rewrites the correction to `-v`.
* `physical_energy_tau083`: the total actual angular energy at a fixed positive sampling radius
  is unchanged.  The real slot is literally the same graph point; the imaginary slot is the
  HONEST NEGATION of the graph point (`corePoint_neg083`, proved through `Subtype.ext` on
  `corePoint_val` together with the accepted `valueRep_smul` / `angularRep_smul`), and the
  literal `KWAngularCoreEnergy.Q` is even (`Q_neg083`).

No alternate norm, no finite coefficient substitute, no change to `Q`, the measures or the
radius.  No `sorry`, no custom axiom, no extra hypothesis. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWConjEnergy083

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070
open KWValueCarrier KWAngularCarrier KWAngularCoreLinear KWAngularClosedGraph
open scoped ContDiff RealInnerProductSpace

/-! ## 1. Negation of a correction -/

/-- Proof irrelevance transports the value representative along an equality of corrections. -/
theorem valueRep_congr {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (h : v = w) (r : ℝ) : valueRep hv r = valueRep hw r := by
  subst h; rfl

/-- Proof irrelevance transports the angular representative along an equality of corrections. -/
theorem angularRep_congr {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (h : v = w) (r : ℝ) : angularRep hv r = angularRep hw r := by
  subst h; rfl

/-- The actual global core predicate is closed under negation (via the accepted `(-1) •`). -/
theorem sliceCore_neg083 {v : SliceCorrection} (hv : SliceCore v) : SliceCore (-v) := by
  have h := sliceCore_smul (-1 : ℝ) hv
  rwa [neg_one_smul] at h

/-! ## 2. The negated correction gives the negated representatives -/

theorem valueRep_neg083 {v : SliceCorrection} (hv : SliceCore v) (hn : SliceCore (-v)) (r : ℝ) :
    valueRep hn r = -(valueRep hv r) := by
  have h1 : valueRep hn r = valueRep (sliceCore_smul (-1 : ℝ) hv) r :=
    valueRep_congr hn (sliceCore_smul (-1 : ℝ) hv) (neg_one_smul ℝ v).symm r
  rw [h1, valueRep_smul, neg_one_smul]

theorem angularRep_neg083 {v : SliceCorrection} (hv : SliceCore v) (hn : SliceCore (-v)) (r : ℝ) :
    angularRep hn r = -(angularRep hv r) := by
  have h1 : angularRep hn r = angularRep (sliceCore_smul (-1 : ℝ) hv) r :=
    angularRep_congr hn (sliceCore_smul (-1 : ℝ) hv) (neg_one_smul ℝ v).symm r
  rw [h1, angularRep_smul, neg_one_smul]

/-! ## 3. The negated correction gives the negated graph point -/

/-- **The risky interface, done honestly**: the core point of `-v` is the negation in `G` of the
core point of `v`, not merely a point of the same norm. -/
theorem corePoint_neg083 {v : SliceCorrection} (hv : SliceCore v) (hn : SliceCore (-v))
    {r : ℝ} (hr : 0 < r) : corePoint hn hr = -(corePoint hv hr) := by
  refine Subtype.ext ?_
  have hc : ((-(corePoint hv hr) : G) : ValueL2 × AngularL2)
      = -((corePoint hv hr : G) : ValueL2 × AngularL2) := rfl
  rw [hc]
  simp only [corePoint_val, valueRep_neg083 hv hn r, angularRep_neg083 hv hn r]
  rfl

/-! ## 4. The actual angular energy is even -/

theorem Q_neg083 (g : G) : KWAngularCoreEnergy.Q (-g) = KWAngularCoreEnergy.Q g := by
  unfold KWAngularCoreEnergy.Q
  simp only [map_neg, norm_neg, inner_neg_neg]

/-! ## 5. The two deliverables -/

theorem tau_core083 (p : KWOpposite083.Pair083) (h : KWOpposite083.PairCore083 p) :
    KWOpposite083.PairCore083 (KWOpposite083.tau083 p) :=
  ⟨h.1, sliceCore_neg083 h.2⟩

theorem physical_energy_tau083 (p : KWOpposite083.Pair083)
    (hR : SliceCore p.1) (hI : SliceCore p.2)
    (hR' : SliceCore (KWOpposite083.tau083 p).1) (hI' : SliceCore (KWOpposite083.tau083 p).2)
    (r : ℝ) (hr : 0 < r) :
    KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hR' hr)
      + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hI' hr)
    = KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hR hr)
      + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hI hr) := by
  have hI'' : SliceCore (-p.2) := hI'
  have h1 : KWAngularClosedGraph.corePoint hR' hr = KWAngularClosedGraph.corePoint hR hr := rfl
  have h2 : KWAngularClosedGraph.corePoint hI' hr = KWAngularClosedGraph.corePoint hI'' hr := rfl
  rw [h1, h2, corePoint_neg083 hI hI'' hr, Q_neg083]

end KWConjEnergy083

#print axioms KWConjEnergy083.tau_core083
#print axioms KWConjEnergy083.physical_energy_tau083

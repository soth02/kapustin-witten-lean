import CoreHardy

/-! # Packet 029 — frozen scalar interface for the actual-core scalar integration by parts

Plan `work/auto-kw-angular-review-028/NEXT-PLAN.md`, slot 3 of `angular-027-036`.

This module freezes the two constructions the scalar route needs, on the **actual** accepted data
(`SliceCorrection`, `sliceCoefficient`, `SliceCore`, `valueOutput`, `angularOutput`, `angularDeriv`):

* `slotEmbed a p v` — the correction whose only nonzero slot is `p`, carrying the scalar slot `a`
  of `v`.  `slotEmbed_core` shows it is again a `SliceCore`, so the accepted hemisphere pairing
  applies to it verbatim; `sliceCoefficient_slotEmbed` is the collapse identity.
* `coordMul k v` — every coefficient multiplied by the normalized coordinate `z k / spatialR z`.
  Only its *definition* is frozen here; its core membership is the open obligation recorded in
  `RESULT.md`.

Nothing here integrates by parts, assumes an integral identity, or introduces a new axiom. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWScalarIBP

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The scalar source of one slot -/

/-- The scalar field carried by slot `a` of the actual correction `v`. -/
def slotFun (v : SliceCorrection) (a : Slot) : SpatialPoint → ℝ := fun z => sliceCoefficient v z a

@[simp] theorem slotFun_apply (v : SliceCorrection) (a : Slot) (z : SpatialPoint) :
    slotFun v a z = sliceCoefficient v z a := rfl

/-! ## 2. `slotEmbed`: put one scalar into one slot -/

/-- `slotEmbed a p v` is the correction whose only nonzero slot is `p`, carrying `slotFun v a`. -/
noncomputable def slotEmbed (a p : Slot) (v : SliceCorrection) : SliceCorrection :=
  (fun z c k => if ((0 : Fin 2), c, k) = p then slotFun v a z else 0,
   fun z c k => if ((1 : Fin 2), c, k) = p then slotFun v a z else 0)

/-- **Collapse identity**: all slots but `p` vanish. -/
theorem sliceCoefficient_slotEmbed (a p : Slot) (v : SliceCorrection) (z : SpatialPoint) (s : Slot) :
    sliceCoefficient (slotEmbed a p v) z s = if s = p then slotFun v a z else 0 := by
  obtain ⟨s1, s2, s3⟩ := s
  fin_cases s1 <;> simp [sliceCoefficient, slotEmbed, Prod.ext_iff]

/-- The sampled value profile of `slotEmbed` is the scalar profile in slot `p`. -/
theorem valueOutput_slotEmbed (a p : Slot) (v : SliceCorrection) (r : ℝ)
    (u : sphere (0 : E3) 1) (s : Slot) :
    valueOutput (slotEmbed a p v) r u s = if s = p then slotFun v a (polarR r u) else 0 :=
  sliceCoefficient_slotEmbed a p v (polarR r u) s

/-- The sampled angular-derivative slots of `slotEmbed`. -/
theorem derivPart_slotEmbed (a p : Slot) (v : SliceCorrection) (r : ℝ)
    (u : sphere (0 : E3) 1) (j : Fin 3) (s : Slot) :
    derivPart (angularOutput (slotEmbed a p v) r u) j s
      = if s = p then angularDeriv (slotFun v a) u r j else 0 := by
  rw [derivPart_angularOutput]
  by_cases h : s = p
  · subst h
    simp only [if_pos rfl]
    congr 1
    funext q
    exact sliceCoefficient_slotEmbed a s v q s ▸ by simp
  · simp only [if_neg h]
    have : (fun q => sliceCoefficient (slotEmbed a p v) q s) = fun _ => (0 : ℝ) := by
      funext q; rw [sliceCoefficient_slotEmbed]; simp [h]
    rw [this]
    simp [angularDeriv]

/-! ## 3. Core membership of `slotEmbed` -/

theorem slotFun_contDiff {v : SliceCorrection} (hv : SliceCore v) (a : Slot) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (slotFun v a) := by
  have h := hv.1
  by_cases ha : a.1 = 0
  · have he : slotFun v a = fun z => (sliceValue v z).1 a.2.1 a.2.2 := by
      funext z; simp [slotFun, sliceCoefficient, sliceValue, ha]
    rw [he]
    exact contDiff_pi.1 (contDiff_pi.1 (contDiff_fst.comp h) a.2.1) a.2.2
  · have he : slotFun v a = fun z => (sliceValue v z).2 a.2.1 a.2.2 := by
      funext z; simp [slotFun, sliceCoefficient, sliceValue, ha]
    rw [he]
    exact contDiff_pi.1 (contDiff_pi.1 (contDiff_snd.comp h) a.2.1) a.2.2

theorem slotFun_eq_zero {v : SliceCorrection} (a : Slot) {z : SpatialPoint}
    (hz : sliceValue v z = 0) : slotFun v a z = 0 := by
  have h1 : v.1 z = 0 := congrArg Prod.fst hz
  have h2 : v.2 z = 0 := congrArg Prod.snd hz
  by_cases ha : a.1 = 0
  · simp [slotFun, sliceCoefficient, ha, h1]
  · simp [slotFun, sliceCoefficient, ha, h2]

theorem sliceValue_slotEmbed_eq_zero (a p : Slot) (v : SliceCorrection) {z : SpatialPoint}
    (hz : sliceValue v z = 0) : sliceValue (slotEmbed a p v) z = 0 := by
  have h0 : sliceCoefficient v z a = 0 := slotFun_eq_zero a hz
  ext <;> simp [sliceValue, slotEmbed, h0]

theorem support_slotEmbed_subset (a p : Slot) (v : SliceCorrection) :
    Function.support (sliceValue (slotEmbed a p v)) ⊆ Function.support (sliceValue v) := by
  intro z hz
  by_contra hcon
  exact hz (sliceValue_slotEmbed_eq_zero a p v (by simpa [Function.mem_support, not_not] using hcon))

/-- **`slotEmbed` is again a core field.** -/
theorem slotEmbed_core {v : SliceCorrection} (hv : SliceCore v) (a p : Slot) :
    SliceCore (slotEmbed a p v) := by
  have hs : ContDiff ℝ (∞ : WithTop ℕ∞) (slotFun v a) := slotFun_contDiff hv a
  have hz : ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : SpatialPoint => (0:ℝ)) := contDiff_const
  refine ⟨?_, hv.2.1.mono (support_slotEmbed_subset a p v),
    subset_trans (closure_mono (support_slotEmbed_subset a p v)) hv.2.2⟩
  refine ContDiff.prodMk ?_ ?_ <;>
    · refine contDiff_pi.2 fun c => contDiff_pi.2 fun k => ?_
      dsimp only [slotEmbed]
      split
      · exact hs
      · exact hz

/-! ## 4. `coordMul`: multiplication by a normalized coordinate (definition only) -/

/-- `coordMul k v`: every coefficient multiplied by `z k / spatialR z`. -/
def coordMul (k : Fin 3) (v : SliceCorrection) : SliceCorrection :=
  (fun z c l => (z k / spatialR z) * v.1 z c l, fun z c l => (z k / spatialR z) * v.2 z c l)

@[simp] theorem sliceCoefficient_coordMul (k : Fin 3) (v : SliceCorrection)
    (z : SpatialPoint) (s : Slot) :
    sliceCoefficient (coordMul k v) z s = (z k / spatialR z) * sliceCoefficient v z s := by
  obtain ⟨s1, s2, s3⟩ := s
  fin_cases s1 <;> simp [sliceCoefficient, coordMul]

end KWScalarIBP

end

#print axioms KWScalarIBP.slotEmbed_core
#print axioms KWScalarIBP.sliceCoefficient_slotEmbed
#print axioms KWScalarIBP.derivPart_slotEmbed

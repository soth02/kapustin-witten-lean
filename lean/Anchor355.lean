import RJet355
import ReviewN349R

/-!
# Job 355 (b): the L-5178dbce4072 one-fixture principal-term anchor

The principal rows of an output in the `Hpt` convention are `normalize (orderedRows 0 0 0 0 da db)` at its own jets
(background and values set to `0`).  With R-JET (`RJet355`) the principal rows of `Hpt d v z` (060 slice jets) and of
`knotHOutN p v z` (015 jets) coincide at every `v z` and every row; the explicit fixture `vfix` (`a_0 = x e_0`,
`b = 0`, jets `= jw 1`) makes them nonzero, and at the same fixture the old 309 (un-normalized) binding does not
match (review 349 `mixed_convention_ne`).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S10RJet355

open KWA3StaticSlices KWStaticKWAlgebra KWAngularOperator KWKnotModel110
open KWPrincipalSymbol KWOperatorConjugation KWA3OutputL2 KWAlignedAugmentedSource KWEnergyStepC3S10N349
open KWEnergyStepC3S10N349.FirstTest

/-- Principal (jet) rows of `Hpt d v z`: the 060 slice jets through `normalize ∘ orderedRows` (no background). -/
def principalHpt (v : SliceCorrection) (z : SpatialPoint) : Fin 8 → Fin 3 → ℝ :=
  KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (sliceJets v.1 z) (sliceJets v.2 z))

/-- Principal (jet) rows of `knotHOutN p v z`: the 015 jets through the same head. -/
def principalKnotN (v : SliceCorrection) (z : SpatialPoint) : Fin 8 → Fin 3 → ℝ :=
  KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (jetsA v z) (jetsB v z))

/-- Principal (jet) rows of the old 309 binding `knotHOut` (no `normalize`). -/
def principalKnot309 (v : SliceCorrection) (z : SpatialPoint) : Fin 8 → Fin 3 → ℝ :=
  orderedRows 0 0 0 0 (jetsA v z) (jetsB v z)

/-- **Anchor, every point and row**: the principal rows of `Hpt` and `knotHOutN` agree (R-JET). -/
theorem anchor_all (v : SliceCorrection) (z : SpatialPoint) (ρ : Fin 8) :
    principalHpt v z ρ = principalKnotN v z ρ := by
  rw [principalHpt, principalKnotN, jet_a, jet_b]

/-- The fixture field: `a_0 = x · e_0`, all other components `0`, `b = 0` (explicit, not compactly supported). -/
noncomputable def vfix : SliceCorrection :=
  (fun q => fun i k => if i = 0 ∧ k = 0 then q 0 else 0, fun _ => 0)

/-- The fixture point. -/
noncomputable def zfix : SpatialPoint := ![1, 2, 3]

theorem scd_self (z : SpatialPoint) (j : Fin 3) : spatialCoordDeriv (fun q => q j) z j = 1 := by
  simp [spatialCoordDeriv]

theorem scd_other (z : SpatialPoint) (a j : Fin 3) (h : a ≠ j) :
    spatialCoordDeriv (fun q => q a) z j = 0 := by
  simp [spatialCoordDeriv, Function.update_of_ne h]

theorem scd_zero (z : SpatialPoint) (j : Fin 3) : spatialCoordDeriv (fun _ => (0 : ℝ)) z j = 0 := by
  simp [spatialCoordDeriv]

/-- The 060 jets of the fixture are `jw 1` (`∂_x a_0 = e_0`, all else `0`). -/
theorem sliceJets_vfix_a (z : SpatialPoint) : sliceJets vfix.1 z = jw 1 := by
  funext i l k
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [sliceJets, jw]
  · show spatialCoordDeriv (fun q => vfix.1 q l k) z j = jw 1 j.succ l k
    fin_cases j <;> fin_cases l <;> fin_cases k <;>
      simp [vfix, jw, scd_self, scd_other, scd_zero]

theorem sliceJets_vfix_b (z : SpatialPoint) : sliceJets vfix.2 z = 0 := by
  funext i l k
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [sliceJets]
  · show spatialCoordDeriv (fun q => vfix.2 q l k) z j = 0
    simp [vfix, scd_zero]

/-- **One-fixture anchor (b)**: at `vfix, zfix` every principal row of `Hpt` and `knotHOutN` matches, and the
principal part is nonzero (slot `(0,0)` of the un-normalized rows is `-1`, `normalize` preserves the norm). -/
theorem anchor_fixture :
    (∀ ρ, principalHpt vfix zfix ρ = principalKnotN vfix zfix ρ) ∧
    principalHpt vfix zfix = KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (jw 1) 0) ∧
    pack (principalHpt vfix zfix) ≠ 0 := by
  have hP : principalHpt vfix zfix = KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (jw 1) 0) := by
    rw [principalHpt, sliceJets_vfix_a, sliceJets_vfix_b]
  refine ⟨anchor_all vfix zfix, hP, ?_⟩
  intro h0
  have hn := congrArg norm h0
  rw [hP, KWA3StaticTimeSplit.normalize_pack_norm, norm_zero, norm_eq_zero] at hn
  have := congrArg (fun x : OutputValue => x (0, 0)) hn
  simp only [PiLp.zero_apply] at this
  rw [k1_axis1.2] at this
  norm_num at this

/-- The fixture at a `SliceCore` field: `v = 0` (`SliceCore` proved), where both principal parts are `0`. -/
theorem sliceCore_zero : KWA3SliceCore.SliceCore (0 : SliceCorrection) := by
  refine ⟨?_, ?_, ?_⟩
  · have : KWA3SliceCore.sliceValue (0 : SliceCorrection) = fun _ => 0 := by
      funext z; rfl
    rw [this]; exact contDiff_const
  · have : KWA3SliceCore.sliceValue (0 : SliceCorrection) = 0 := by
      funext z; rfl
    rw [this]; exact HasCompactSupport.zero
  · have : KWA3SliceCore.sliceValue (0 : SliceCorrection) = 0 := by
      funext z; rfl
    rw [this]; intro x hx; simp [tsupport, Function.support_zero] at hx

theorem anchor_sliceCore_zero (ρ : Fin 8) :
    principalHpt 0 zfix ρ = principalKnotN 0 zfix ρ := anchor_all 0 zfix ρ

end KWEnergyStepC3S10RJet355

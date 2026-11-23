import RevEuclid147
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Topology.UniformSpace.Cauchy

/-! # Job energy-restriction-compact-lean-170: R-087 Lean twin (frozen statement + S3 reduction)

Frozen statement (card ENERGY-SPACE-RESTRICTION-COMPACT-Lean): for every ρ ≥ 0,
`IsCompactOperator (restrictKE ρ hρ)` from ONE named hypothesis `HRK ρ`: the set of L²(U)-classes of
C_c^∞(U; ℝ²⁴) fields with literal H¹ energy ≤ 1 is totally bounded in `Lp SlotValue 2 (volume.restrict U)`,
U = {Euclidean radius < 2ρ+2} ∩ spatialH (158 PROOF: B' ∩ X), ∇ = the literal `spatialCoordDeriv`.
`HRK` mentions only pinned objects (no free ℝ / Prop parameter).  It is the GT Thm 7.22 input (IMP-RK), a deep
literature input: it stays a named hypothesis.

Compiled here: the definitions, `Primary170` (the frozen statement as a Prop, NOT proved), the 158 S3
density reduction `compact_of_coreImage_totallyBounded` (operator compact ⇐ image of the dense core's unit
ball totally bounded), and the non-vacuity rows for `rkFamily`. -/

set_option autoImplicit false
noncomputable section
namespace KWEnergyRestrict170

open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy KWCSliceJets
open KWRegularityImports KWE3JetCarrier121 KWE3RestrictK147 KWE3RestrictK147Rev
open MeasureTheory Set Filter Metric

/-- The half-ball `U = {√(z₀²+z₁²+z₂²) < 2ρ+2} ∩ spatialH` (158 PROOF: `B' ∩ X`, radius a+1, a = 2ρ+1). -/
def Uset (ρ : ℝ) : Set SpatialPoint :=
  {z | Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) < 2 * ρ + 2} ∩ spatialH

/-- Literal H¹ energy on `U`: `∫_U ‖w‖² + Σ_axis Σ_slot (spatialCoordDeriv w_slot · axis)²`. -/
def h1EnergyOn (U : Set SpatialPoint) (w : SpatialPoint → SlotValue) : ℝ :=
  ∫ z in U, (‖w z‖ ^ 2 +
    ∑ a : Fin 3, ∑ i : Slot, (spatialCoordDeriv (fun q => w q i) z a) ^ 2)

/-- The Rellich family: L²(U)-classes of C_c^∞ fields supported in `U` with H¹ energy ≤ 1. -/
def rkFamily (ρ : ℝ) : Set (Lp SlotValue 2 (volume.restrict (Uset ρ))) :=
  {f | ∃ w : SpatialPoint → SlotValue, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w ∧ HasCompactSupport w ∧
      tsupport w ⊆ Uset ρ ∧ h1EnergyOn (Uset ρ) w ≤ 1 ∧
      (f : SpatialPoint → SlotValue) =ᵐ[volume.restrict (Uset ρ)] w}

/-- **hRK** (IMP-RK, GT Thm 7.22 W₀^{1,2}(U) ↪ L²(U), n = 3, p = q = 2) on the concrete objects. -/
def HRK (ρ : ℝ) : Prop := TotallyBounded (rkFamily ρ)

/-- **Primary (frozen, not proved here)**. -/
def Primary170 : Prop :=
  ∀ (ρ : ℝ) (hρ : 0 ≤ ρ), HRK ρ → IsCompactOperator (restrictKE ρ hρ)

/-! ## S3 density reduction (158 PROOF S3, the functional-analytic half) -/

/-- The dense core of E3 (121 `coreElement_denseRange`). -/
def coreSet : Set E3 := range fun v : {v : SliceCorrection // SliceCore v} => coreElement v.1 v.2

/-- Image of the core's open unit ball under `restrictKE`. -/
def coreImage (ρ : ℝ) (hρ : 0 ≤ ρ) : Set (Lp SlotValue 2 (spatialMeasure.restrict (KsetE ρ))) :=
  restrictKE ρ hρ '' (ball (0 : E3) 1 ∩ coreSet)

theorem ball_subset_closure_core : ball (0 : E3) 1 ⊆ closure (ball (0 : E3) 1 ∩ coreSet) := by
  have hD : Dense coreSet := coreElement_denseRange
  exact Dense.open_subset_closure_inter hD isOpen_ball

/-- **S3 reduction**: if the core image is totally bounded, `restrictKE ρ hρ` is compact. -/
theorem compact_of_coreImage_totallyBounded (ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : TotallyBounded (coreImage ρ hρ)) : IsCompactOperator (restrictKE ρ hρ) := by
  have key : ⇑(restrictKE ρ hρ) '' ball (0 : E3) 1 ⊆ closure (coreImage ρ hρ) := by
    intro y hy
    have h1 : ⇑(restrictKE ρ hρ) '' closure (ball (0 : E3) 1 ∩ coreSet) ⊆
        closure (⇑(restrictKE ρ hρ) '' (ball (0 : E3) 1 ∩ coreSet)) :=
      image_closure_subset_closure_image (restrictKE ρ hρ).continuous
    exact h1 (image_mono ball_subset_closure_core hy)
  have hc : IsCompact (closure (coreImage ρ hρ)) :=
    isCompact_of_totallyBounded_isClosed h.closure isClosed_closure
  have hc' : IsCompact (closure (⇑(restrictKE ρ hρ) '' ball (0 : E3) 1)) :=
    hc.of_isClosed_subset isClosed_closure (closure_minimal key isClosed_closure)
  exact (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image
    ⇑(restrictKE ρ hρ)).2 ⟨ball (0 : E3) 1, ball_mem_nhds _ one_pos, hc'⟩

/-- Equivalent form of the primary: it suffices to show `HRK ρ → TotallyBounded (coreImage ρ hρ)`
(158 S1 + S2 + the L²(U) → L²(K∩X) restriction), the step NOT compiled here. -/
theorem primary_of_coreStep
    (hstep : ∀ (ρ : ℝ) (hρ : 0 ≤ ρ), HRK ρ → TotallyBounded (coreImage ρ hρ)) : Primary170 :=
  fun ρ hρ hRK => compact_of_coreImage_totallyBounded ρ hρ (hstep ρ hρ hRK)

/-! ## Non-vacuity rows for the family in `HRK` -/

theorem zero_mem_rkFamily (ρ : ℝ) : (0 : Lp SlotValue 2 (volume.restrict (Uset ρ))) ∈ rkFamily ρ := by
  refine ⟨0, contDiff_const, HasCompactSupport.zero, fun x hx => by first | simp [tsupport] at hx | simp [tsupport, Function.support] at hx, ?_, Lp.coeFn_zero _ _ _⟩
  all_goals simp [h1EnergyOn, spatialCoordDeriv]

/-- Finite-dimensional subfamily witness (ρ = 0 included): the family cut to any finite-dimensional
submodule and a bounded ball is totally bounded (so `HRK`'s shape is satisfiable in finite dimension). -/
theorem rkFamily_finiteDim_totallyBounded (ρ : ℝ) (V : Submodule ℝ (Lp SlotValue 2 (volume.restrict (Uset ρ))))
    [FiniteDimensional ℝ V] (r : ℝ) :
    TotallyBounded (rkFamily ρ ∩ ((V : Set _) ∩ closedBall 0 r)) := by
  have hcpt : IsCompact ((V : Set (Lp SlotValue 2 (volume.restrict (Uset ρ)))) ∩ closedBall 0 r) := by
    have h1 : IsCompact (closedBall (0 : V) r) := isCompact_closedBall 0 r
    have h2 := h1.image (continuous_subtype_val)
    convert h2 using 1
    ext x; constructor
    · rintro ⟨hxV, hx⟩; exact ⟨⟨x, hxV⟩, by simpa using hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, by simpa using hy⟩
  exact hcpt.totallyBounded.subset inter_subset_right

theorem rkFamily_nonvacuous_zero :
    (rkFamily 0 ∩ (((⊥ : Submodule ℝ (Lp SlotValue 2 (volume.restrict (Uset 0)))) : Set _) ∩ closedBall 0 1)).Nonempty ∧
    TotallyBounded (rkFamily 0 ∩ (((⊥ : Submodule ℝ (Lp SlotValue 2 (volume.restrict (Uset 0)))) : Set _) ∩ closedBall 0 1)) :=
  ⟨⟨0, zero_mem_rkFamily 0, Submodule.zero_mem _, by simp⟩, rkFamily_finiteDim_totallyBounded 0 ⊥ 1⟩

end KWEnergyRestrict170

#print axioms KWEnergyRestrict170.compact_of_coreImage_totallyBounded
#print axioms KWEnergyRestrict170.primary_of_coreStep
#print axioms KWEnergyRestrict170.zero_mem_rkFamily
#print axioms KWEnergyRestrict170.rkFamily_nonvacuous_zero

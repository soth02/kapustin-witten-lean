import CSliceCarrier
import CSliceMultiplier

/-! # The physical slice value and its bounded restriction to a half-ball

`KWCSliceCarrier.SliceCarrier` is the **energy completion**: an element `X`
records 96 Euclidean coefficients per point, of which slot `0` is the Hardy
quotient `coefficient / z 2` and slots `1..3` are the transverse derivatives.

This file recovers the **physical field itself** from a carrier element, as
`height * (its Hardy slot)`, and restricts it to a bounded half-ball.

Three different spaces are involved and are **not** identified:
* `SliceJetL2` — the energy jet space (96 slots) the carrier sits inside;
* `PhysicalL2 R` — physical 24-component `L2` on the bounded half-ball `K R`;
* `SliceOutputL2` — the codomain of the 001 transverse forward operator.

**Norm conventions, stated explicitly.**
* `SpatialPoint = Fin 3 → ℝ` carries the Pi (supremum) norm, so
  `Metric.closedBall 0 R` is the coordinate box `|z j| ≤ R`, and
  `‖z 2‖ ≤ ‖z‖` (`norm_le_pi_norm`).  The height cap used below is literal:
  `0 < z 2 ≤ ‖z‖ ≤ R` on `K R`.
* `SliceJetValue = EuclideanSpace ℝ (Fin 4 × Slot)` and
  `PhysicalValue = EuclideanSpace ℝ Slot` carry the **Euclidean** (`PiLp 2`)
  norms, and the Hardy block map is a coordinate-block projection between
  them, of norm `≤ 1`.
-/

noncomputable section
set_option maxHeartbeats 1000000
namespace KWCPhysicalSlice

open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWCSliceJets KWCSliceCarrier
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWStaticKWAlgebra MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

/-! ## The 24 physical components and the Hardy block -/

/-- The literal 24 physical field components, Euclidean. -/
abbrev PhysicalValue := EuclideanSpace ℝ Slot

/-- The Hardy block of a 96-slot energy jet: the 24 slot-`0` entries. -/
def hardyFun (w : SliceJetValue) : PhysicalValue :=
  (WithLp.equiv 2 _).symm (fun i : Slot => w (0, i))

@[simp] theorem hardyFun_apply (w : SliceJetValue) (i : Slot) :
    hardyFun w i = w (0, i) := rfl

theorem hardyFun_norm_le (w : SliceJetValue) : ‖hardyFun w‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  have h : ∑ j : Fin 4 × Slot, ‖w j‖ ^ 2 = ∑ a : Fin 4, ∑ i : Slot, ‖w (a, i)‖ ^ 2 :=
    Fintype.sum_prod_type _
  rw [h]
  simp only [hardyFun_apply]
  exact Finset.single_le_sum (f := fun a : Fin 4 => ∑ i : Slot, ‖w (a, i)‖ ^ 2)
    (fun a _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ 0)

def hardyLinear : SliceJetValue →ₗ[ℝ] PhysicalValue where
  toFun := hardyFun
  map_add' := by intro x y; ext i; simp
  map_smul' := by intro c x; ext i; simp

/-- The Hardy block as a bounded operator of norm at most one. -/
def hardyBlock : SliceJetValue →L[ℝ] PhysicalValue :=
  hardyLinear.mkContinuous 1 (by intro x; simpa using hardyFun_norm_le x)

@[simp] theorem hardyBlock_apply (w : SliceJetValue) : hardyBlock w = hardyFun w := rfl

theorem hardyBlock_norm_le : ‖hardyBlock‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ## The bounded half-ball `K R` -/

/-- **`K R`**: the bounded half-ball of the physical slice — the open
half-space `0 < z 2` intersected with the closed ball of radius `R`. -/
def physicalBall (R : ℝ) : Set SpatialPoint := spatialH ∩ Metric.closedBall 0 R

theorem mem_physicalBall {R : ℝ} {z : SpatialPoint} :
    z ∈ physicalBall R ↔ 0 < z 2 ∧ ‖z‖ ≤ R := by
  simp [physicalBall, spatialH, Metric.mem_closedBall, dist_zero_right]

/-- The literal height cap on the half-ball: `0 < z 2 ≤ R`. -/
theorem height_le_of_mem_physicalBall {R : ℝ} {z : SpatialPoint} (hz : z ∈ physicalBall R) :
    0 < z 2 ∧ z 2 ≤ R := by
  obtain ⟨h1, h2⟩ := mem_physicalBall.mp hz
  exact ⟨h1, le_trans (le_trans (le_abs_self _) (by simpa using norm_le_pi_norm z 2)) h2⟩

theorem abs_height_le_of_mem_physicalBall {R : ℝ} {z : SpatialPoint} (hz : z ∈ physicalBall R) :
    |z 2| ≤ R := by
  obtain ⟨h1, h2⟩ := height_le_of_mem_physicalBall hz
  rw [abs_of_pos h1]; exact h2

theorem isOpen_spatialH : IsOpen spatialH :=
  isOpen_lt continuous_const (continuous_apply 2)

theorem measurableSet_spatialH : MeasurableSet spatialH :=
  isOpen_spatialH.measurableSet

theorem measurableSet_physicalBall (R : ℝ) : MeasurableSet (physicalBall R) :=
  measurableSet_spatialH.inter Metric.isClosed_closedBall.measurableSet

/-- The physical measure on the half-ball. -/
def physicalMeasure (R : ℝ) : Measure SpatialPoint := spatialMeasure.restrict (physicalBall R)

/-- **Physical 24-component `L2` restricted to `K R`.** -/
abbrev PhysicalL2 (R : ℝ) := Lp PhysicalValue 2 (physicalMeasure R)

theorem ae_mem_physicalBall (R : ℝ) : ∀ᵐ z ∂(physicalMeasure R), z ∈ physicalBall R :=
  ae_restrict_mem (measurableSet_physicalBall R)

theorem ae_pos_height (R : ℝ) : ∀ᵐ z ∂(physicalMeasure R), 0 < z 2 := by
  filter_upwards [ae_mem_physicalBall R] with z hz using (mem_physicalBall.mp hz).1

theorem ae_pos_height_spatial : ∀ᵐ z ∂spatialMeasure, 0 < z 2 := by
  have := ae_restrict_mem (μ := (volume : Measure SpatialPoint)) measurableSet_spatialH
  filter_upwards [this] with z hz using hz


/-! ## Restriction of an `L2` class to a measurable subset (norm at most one) -/

section Restrict
set_option linter.unusedSectionVars false
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def restrictFun (s : Set α) (X : Lp E 2 μ) : Lp E 2 (μ.restrict s) :=
  ((Lp.memLp X).mono_measure Measure.restrict_le_self).toLp (fun z => X z)

theorem restrictFun_represents (s : Set α) (X : Lp E 2 μ) :
    (fun z => (restrictFun s X) z) =ᵐ[μ.restrict s] fun z => (X : α → E) z :=
  MemLp.coeFn_toLp _

theorem restrictFun_norm_le (s : Set α) (X : Lp E 2 μ) : ‖restrictFun s X‖ ≤ ‖X‖ := by
  rw [restrictFun, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top X)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

def restrictLinear (s : Set α) : Lp E 2 μ →ₗ[ℝ] Lp E 2 (μ.restrict s) where
  toFun := restrictFun s
  map_add' X Y := by
    ext1
    filter_upwards [restrictFun_represents s (X + Y), restrictFun_represents s X,
      restrictFun_represents s Y,
      (Lp.coeFn_add X Y).filter_mono (ae_mono Measure.restrict_le_self),
      Lp.coeFn_add (restrictFun s X) (restrictFun s Y)] with z h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply]
  map_smul' c X := by
    dsimp
    ext1
    filter_upwards [restrictFun_represents s (c • X), restrictFun_represents s X,
      (Lp.coeFn_smul c X).filter_mono (ae_mono Measure.restrict_le_self),
      Lp.coeFn_smul c (restrictFun s X)] with z h1 h2 h3 h4
    rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply]

/-- Restriction of the `L2` class to `s`, of operator norm at most one. -/
def restrictL (s : Set α) : Lp E 2 μ →L[ℝ] Lp E 2 (μ.restrict s) :=
  (restrictLinear s).mkContinuous 1 (by intro X; simpa using restrictFun_norm_le s X)

@[simp] theorem restrictL_apply (s : Set α) (X : Lp E 2 μ) : restrictL s X = restrictFun s X := rfl

end Restrict

/-! ## The pointwise physical multiplier -/

/-- Scaling the Hardy block by a real number. -/
def scaleBlock (c : ℝ) : SliceJetValue →L[ℝ] PhysicalValue := c • hardyBlock

@[simp] theorem scaleBlock_apply (c : ℝ) (w : SliceJetValue) :
    scaleBlock c w = c • hardyFun w := rfl

theorem scaleBlock_norm_le (c : ℝ) : ‖scaleBlock c‖ ≤ |c| := by
  refine le_trans (ContinuousLinearMap.opNorm_smul_le c hardyBlock) ?_
  rw [Real.norm_eq_abs]
  calc |c| * ‖hardyBlock‖ ≤ |c| * 1 :=
        mul_le_mul_of_nonneg_left hardyBlock_norm_le (abs_nonneg c)
    _ = |c| := mul_one _

def blockMult (w : SpatialPoint → ℝ) : SpatialPoint → (SliceJetValue →L[ℝ] PhysicalValue) :=
  fun z => scaleBlock (w z)

theorem blockMult_aestronglyMeasurable (w : SpatialPoint → ℝ) (hw : Measurable w)
    (μ : Measure SpatialPoint) : AEStronglyMeasurable (blockMult w) μ := by
  have hc : Continuous scaleBlock := continuous_id.smul continuous_const
  exact hc.comp_aestronglyMeasurable hw.aestronglyMeasurable


/-! ## The bounded physical restriction -/

/-- **The generic bounded restriction.**  Multiply the Hardy block of the
energy jet by a measurable weight `w`, bounded by `C` on the half-ball, and
restrict the resulting `L2` class to the half-ball.  The composite is a
bounded linear map from the energy carrier into physical 24-component `L2`
on `K R`. -/
def physRestrict (R : ℝ) (w : SpatialPoint → ℝ) (hw : Measurable w) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ z ∈ physicalBall R, |w z| ≤ C) : SliceCarrier →L[ℝ] PhysicalL2 R :=
  (KWCSliceMultiplier.multiplier (μ := physicalMeasure R) (blockMult w)
      (blockMult_aestronglyMeasurable w hw _) C hC
      (by
        filter_upwards [ae_mem_physicalBall R] with z hz
        exact le_trans (scaleBlock_norm_le (w z)) (hb z hz))).comp
    ((restrictL (physicalBall R)).comp carrierInclusion)

theorem physRestrict_represents (R : ℝ) (w : SpatialPoint → ℝ) (hw : Measurable w)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z ∈ physicalBall R, |w z| ≤ C) (X : SliceCarrier) :
    (fun z => (physRestrict R w hw C hC hb X) z) =ᵐ[physicalMeasure R]
      fun z => (w z) • hardyFun ((X : SliceJetL2) z) := by
  have hbnd : ∀ᵐ z ∂(physicalMeasure R), ‖blockMult w z‖ ≤ C := by
    filter_upwards [ae_mem_physicalBall R] with z hz
    exact le_trans (scaleBlock_norm_le (w z)) (hb z hz)
  have h1 : (fun z => (physRestrict R w hw C hC hb X) z) =ᵐ[physicalMeasure R]
      fun z => (blockMult w z)
        ((restrictFun (physicalBall R) (carrierInclusion X) : SpatialPoint → SliceJetValue) z) :=
    KWCSliceMultiplier.multiplier_represents (μ := physicalMeasure R) (blockMult w)
      (blockMult_aestronglyMeasurable w hw _) C hC hbnd
      (restrictFun (physicalBall R) (carrierInclusion X))
  have h2 := restrictFun_represents (physicalBall R) (carrierInclusion X)
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2]
  rfl

theorem physRestrict_norm_le (R : ℝ) (w : SpatialPoint → ℝ) (hw : Measurable w)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z ∈ physicalBall R, |w z| ≤ C) (X : SliceCarrier) :
    ‖physRestrict R w hw C hC hb X‖ ≤ C * ‖X‖ := by
  have hmul : ‖KWCSliceMultiplier.multiply (μ := physicalMeasure R) (blockMult w)
      (blockMult_aestronglyMeasurable w hw _) C
      (by
        filter_upwards [ae_mem_physicalBall R] with z hz
        exact le_trans (scaleBlock_norm_le (w z)) (hb z hz))
      (restrictL (physicalBall R) (carrierInclusion X))‖ ≤
      C * ‖restrictL (physicalBall R) (carrierInclusion X)‖ :=
    KWCSliceMultiplier.multiply_norm _ _ C hC _ _
  refine le_trans hmul ?_
  refine mul_le_mul_of_nonneg_left ?_ hC
  exact le_trans (restrictFun_norm_le _ _) (le_of_eq rfl)


/-! ## The reconstructed physical field -/

/-- The reconstruction map on a raw representative: **height times its Hardy
slot**, component by component. -/
def physicalOf (f : SpatialPoint → SliceJetValue) : SpatialPoint → PhysicalValue :=
  fun z => (z 2) • hardyFun (f z)

/-- **`physicalValue X`** — the a.e. physical field recovered from a carrier
element `X`: at each point, the height `z 2` times the Hardy slot of `X`. -/
def physicalValue (X : SliceCarrier) : SpatialPoint → PhysicalValue :=
  physicalOf (fun z => (X : SliceJetL2) z)

/-- **Representative independence.**  The reconstruction depends on the
representative only through its a.e. class. -/
theorem physicalOf_congr {μ : Measure SpatialPoint} {f g : SpatialPoint → SliceJetValue}
    (h : f =ᵐ[μ] g) : physicalOf f =ᵐ[μ] physicalOf g := by
  filter_upwards [h] with z hz
  simp only [physicalOf, hz]

/-- The literal 24 field coefficients of a slice correction, Euclidean. -/
def physicalCoefficients (v : SliceCorrection) (z : SpatialPoint) : PhysicalValue :=
  (WithLp.equiv 2 _).symm (fun i : Slot => sliceCoefficient v z i)

@[simp] theorem physicalCoefficients_apply (v : SliceCorrection) (z : SpatialPoint) (i : Slot) :
    physicalCoefficients v z i = sliceCoefficient v z i := rfl

/-- **The exact formula at a point of the open half-space**: height times the
Hardy slot of the energy jet is the literal field coefficient. -/
theorem physicalOf_sliceEnergyJet (v : SliceCorrection) (z : SpatialPoint) (hz : 0 < z 2) :
    physicalOf (sliceEnergyJet v) z = physicalCoefficients v z := by
  ext i
  simp only [physicalOf, physicalCoefficients_apply, PiLp.smul_apply, hardyFun_apply,
    smul_eq_mul, sliceEnergyJet_hardy]
  field_simp

/-- **The exact formula on compact slice-core elements.** -/
theorem physicalValue_core (v : SliceCorrection) (hv : SliceCore v) :
    physicalValue (sliceCoreElement v hv) =ᵐ[spatialMeasure] physicalCoefficients v := by
  filter_upwards [sliceRepresentative_represents v hv, ae_pos_height_spatial] with z hz hpos
  have h : physicalValue (sliceCoreElement v hv) z = physicalOf (sliceEnergyJet v) z := by
    simp only [physicalValue, physicalOf, sliceCoreElement_val, hz]
  rw [h]
  exact physicalOf_sliceEnergyJet v z hpos

/-! ## The three weights -/

theorem measurable_height : Measurable (fun z : SpatialPoint => z 2) := measurable_pi_apply 2

/-- The bottom boundary strip `{0 < z 2 < δ}` of the half-ball. -/
def stripSet (δ : ℝ) : Set SpatialPoint := {z | z 2 < δ}

/-- The interior part `{δ ≤ z 2}` of the half-ball. -/
def aboveSet (δ : ℝ) : Set SpatialPoint := {z | δ ≤ z 2}

theorem measurableSet_stripSet (δ : ℝ) : MeasurableSet (stripSet δ) :=
  measurableSet_lt measurable_height measurable_const

theorem measurableSet_aboveSet (δ : ℝ) : MeasurableSet (aboveSet δ) :=
  measurableSet_le measurable_const measurable_height

def stripWeight (δ : ℝ) : SpatialPoint → ℝ := (stripSet δ).indicator (fun z => z 2)
def aboveWeight (δ : ℝ) : SpatialPoint → ℝ := (aboveSet δ).indicator (fun z => z 2)

theorem measurable_stripWeight (δ : ℝ) : Measurable (stripWeight δ) :=
  measurable_height.indicator (measurableSet_stripSet δ)

theorem measurable_aboveWeight (δ : ℝ) : Measurable (aboveWeight δ) :=
  measurable_height.indicator (measurableSet_aboveSet δ)

theorem height_bound (R : ℝ) : ∀ z ∈ physicalBall R, |(fun q : SpatialPoint => q 2) z| ≤ max R 0 :=
  fun z hz => le_trans (abs_height_le_of_mem_physicalBall hz) (le_max_left R 0)

/-- **The bottom-strip height cap**: on `K R ∩ {0 < z 2 < δ}` the weight is at
most `δ`; off the strip it vanishes. -/
theorem strip_bound (R δ : ℝ) : ∀ z ∈ physicalBall R, |stripWeight δ z| ≤ max δ 0 := by
  intro z hz
  by_cases h : z ∈ stripSet δ
  · rw [stripWeight, Set.indicator_of_mem h]
    rw [abs_of_pos (mem_physicalBall.mp hz).1]
    exact le_trans (le_of_lt h) (le_max_left δ 0)
  · rw [stripWeight, Set.indicator_of_not_mem h, abs_zero]
    exact le_max_right δ 0

theorem above_bound (R δ : ℝ) : ∀ z ∈ physicalBall R, |aboveWeight δ z| ≤ max R 0 := by
  intro z hz
  by_cases h : z ∈ aboveSet δ
  · rw [aboveWeight, Set.indicator_of_mem h]; exact height_bound R z hz
  · rw [aboveWeight, Set.indicator_of_not_mem h, abs_zero]
    exact le_max_right R 0

/-! ## The bounded restriction to the half-ball, and its two pieces -/

/-- **`restrictBall R`** — the bounded linear map from the transverse energy
carrier into physical 24-component `L2` on the bounded half-ball `K R`,
sending `X` to the a.e. field `z ↦ z 2 • (Hardy slot of X at z)`. -/
def restrictBall (R : ℝ) : SliceCarrier →L[ℝ] PhysicalL2 R :=
  physRestrict R (fun z => z 2) measurable_height (max R 0) (le_max_right R 0) (height_bound R)

/-- The part of `restrictBall R` supported in the bottom strip `{0 < z 2 < δ}`. -/
def restrictStrip (R δ : ℝ) : SliceCarrier →L[ℝ] PhysicalL2 R :=
  physRestrict R (stripWeight δ) (measurable_stripWeight δ) (max δ 0) (le_max_right δ 0)
    (strip_bound R δ)

/-- The part of `restrictBall R` supported above height `δ`. -/
def restrictAbove (R δ : ℝ) : SliceCarrier →L[ℝ] PhysicalL2 R :=
  physRestrict R (aboveWeight δ) (measurable_aboveWeight δ) (max R 0) (le_max_right R 0)
    (above_bound R δ)

theorem restrictBall_represents (R : ℝ) (X : SliceCarrier) :
    (fun z => (restrictBall R X) z) =ᵐ[physicalMeasure R] physicalValue X :=
  physRestrict_represents R (fun z => z 2) measurable_height (max R 0) (le_max_right R 0)
    (height_bound R) X

theorem restrictStrip_represents (R δ : ℝ) (X : SliceCarrier) :
    (fun z => (restrictStrip R δ X) z) =ᵐ[physicalMeasure R]
      fun z => (stripWeight δ z) • hardyFun ((X : SliceJetL2) z) :=
  physRestrict_represents R (stripWeight δ) (measurable_stripWeight δ) (max δ 0)
    (le_max_right δ 0) (strip_bound R δ) X

theorem restrictAbove_represents (R δ : ℝ) (X : SliceCarrier) :
    (fun z => (restrictAbove R δ X) z) =ᵐ[physicalMeasure R]
      fun z => (aboveWeight δ z) • hardyFun ((X : SliceJetL2) z) :=
  physRestrict_represents R (aboveWeight δ) (measurable_aboveWeight δ) (max R 0)
    (le_max_right R 0) (above_bound R δ) X

/-- **`restrictStrip` is the literal indicator cut-off of the reconstructed
field**: `1_{K R ∩ {0 < z 2 < δ}} · v_X`. -/
theorem restrictStrip_indicator (R δ : ℝ) (X : SliceCarrier) :
    (fun z => (restrictStrip R δ X) z) =ᵐ[physicalMeasure R]
      (physicalBall R ∩ stripSet δ).indicator (physicalValue X) := by
  filter_upwards [restrictStrip_represents R δ X, ae_mem_physicalBall R] with z hz hmem
  rw [hz]
  by_cases h : z ∈ stripSet δ
  · rw [Set.indicator_of_mem (Set.mem_inter hmem h), stripWeight, Set.indicator_of_mem h]
    rfl
  · rw [Set.indicator_of_not_mem (fun hc => h hc.2), stripWeight,
      Set.indicator_of_not_mem h, zero_smul]

/-- **The bounded-restriction norm bound**, with the literal height cap of the
half-ball: `‖restrictBall R X‖ ≤ R * ‖X‖`. -/
theorem restrictBall_norm_le (R : ℝ) (hR : 0 ≤ R) (X : SliceCarrier) :
    ‖restrictBall R X‖ ≤ R * ‖X‖ := by
  have h : ‖restrictBall R X‖ ≤ max R 0 * ‖X‖ :=
    physRestrict_norm_le R (fun z => z 2) measurable_height (max R 0) (le_max_right R 0)
      (height_bound R) X
  rwa [max_eq_left hR] at h

/-- **The actual uniform bottom-strip estimate**:
`‖1_{K R ∩ {0 < z 2 < δ}} v_X‖₂ ≤ δ * ‖X‖`, uniformly in `X`. -/
theorem restrictStrip_norm_le (R δ : ℝ) (hδ : 0 ≤ δ) (X : SliceCarrier) :
    ‖restrictStrip R δ X‖ ≤ δ * ‖X‖ := by
  have h : ‖restrictStrip R δ X‖ ≤ max δ 0 * ‖X‖ :=
    physRestrict_norm_le R (stripWeight δ) (measurable_stripWeight δ) (max δ 0)
      (le_max_right δ 0) (strip_bound R δ) X
  rwa [max_eq_left hδ] at h

theorem restrictAbove_norm_le (R δ : ℝ) (hR : 0 ≤ R) (X : SliceCarrier) :
    ‖restrictAbove R δ X‖ ≤ R * ‖X‖ := by
  have h : ‖restrictAbove R δ X‖ ≤ max R 0 * ‖X‖ :=
    physRestrict_norm_le R (aboveWeight δ) (measurable_aboveWeight δ) (max R 0)
      (le_max_right R 0) (above_bound R δ) X
  rwa [max_eq_left hR] at h

/-! ## Separating the boundary strip -/

theorem weight_split (δ : ℝ) (z : SpatialPoint) : aboveWeight δ z + stripWeight δ z = z 2 := by
  by_cases h : δ ≤ z 2
  · have h' : z ∉ stripSet δ := by simpa [stripSet] using h
    rw [aboveWeight, Set.indicator_of_mem (show z ∈ aboveSet δ from h), stripWeight,
      Set.indicator_of_not_mem h', add_zero]
  · have h' : z ∈ stripSet δ := by simpa [stripSet] using lt_of_not_ge h
    rw [aboveWeight, Set.indicator_of_not_mem (show z ∉ aboveSet δ from h), stripWeight,
      Set.indicator_of_mem h', zero_add]

/-- **Exact splitting of the restriction into interior part and boundary
strip**, as operators. -/
theorem restrictBall_eq_above_add_strip (R δ : ℝ) :
    restrictBall R = restrictAbove R δ + restrictStrip R δ := by
  ext X
  filter_upwards [restrictBall_represents R X, restrictAbove_represents R δ X,
    restrictStrip_represents R δ X,
    Lp.coeFn_add (restrictAbove R δ X) (restrictStrip R δ X)] with z h0 h1 h2 h3
  simp only [ContinuousLinearMap.add_apply]
  rw [h0, h3, Pi.add_apply, h1, h2, ← add_smul, weight_split]
  rfl


/-- **The exact formula for the restricted field on compact slice-core
elements**: on `K R`, `restrictBall R` of a core element is literally the 24
field coefficients of that slice correction. -/
theorem restrictBall_core (R : ℝ) (v : SliceCorrection) (hv : SliceCore v) :
    (fun z => (restrictBall R (sliceCoreElement v hv)) z) =ᵐ[physicalMeasure R]
      physicalCoefficients v := by
  have h : physicalValue (sliceCoreElement v hv) =ᵐ[physicalMeasure R] physicalCoefficients v :=
    (physicalValue_core v hv).filter_mono (ae_mono Measure.restrict_le_self)
  exact (restrictBall_represents R (sliceCoreElement v hv)).trans h

/-- **The strip estimate in operator norm.** -/
theorem strip_opNorm_le (R δ : ℝ) (hδ : 0 ≤ δ) : ‖restrictStrip R δ‖ ≤ δ :=
  ContinuousLinearMap.opNorm_le_bound _ hδ (restrictStrip_norm_le R δ hδ)

theorem restrictBall_sub_above (R δ : ℝ) :
    restrictBall R - restrictAbove R δ = restrictStrip R δ := by
  rw [restrictBall_eq_above_add_strip R δ]; abel

/-- **The interior truncations converge to `restrictBall R` in operator
norm**, at the literal rate `δ`. -/
theorem restrictBall_sub_above_opNorm_le (R δ : ℝ) (hδ : 0 ≤ δ) :
    ‖restrictBall R - restrictAbove R δ‖ ≤ δ := by
  rw [restrictBall_sub_above R δ]; exact strip_opNorm_le R δ hδ


/-- The same bound with the difference written in the order the compactness
argument needs.  Stated and proved without any operator-algebra rewriting on
the continuous-linear-map type. -/
theorem above_sub_ball_opNorm_le (R δ : ℝ) (hδ : 0 ≤ δ) :
    ‖restrictAbove R δ - restrictBall R‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro X
  have h : (restrictAbove R δ - restrictBall R) X = -(restrictStrip R δ X) := by
    rw [ContinuousLinearMap.sub_apply, restrictBall_eq_above_add_strip R δ,
      ContinuousLinearMap.add_apply]
    abel
  rw [h, norm_neg]
  exact restrictStrip_norm_le R δ hδ X

end KWCPhysicalSlice

#print axioms KWCPhysicalSlice.physicalValue_core
#print axioms KWCPhysicalSlice.restrictBall_core
#print axioms KWCPhysicalSlice.restrictBall_norm_le
#print axioms KWCPhysicalSlice.restrictStrip_norm_le
#print axioms KWCPhysicalSlice.restrictStrip_indicator
#print axioms KWCPhysicalSlice.restrictBall_eq_above_add_strip
#print axioms KWCPhysicalSlice.restrictBall_sub_above_opNorm_le
#print axioms KWCPhysicalSlice.above_sub_ball_opNorm_le


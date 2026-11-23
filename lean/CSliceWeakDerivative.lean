import CPhysicalSlice
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # The derivative slots are weak derivatives of the reconstructed field

The carrier records, at slot `(axis.succ, i)`, a number that is by
construction the literal coordinate derivative of the field coefficient **on
the compact core**.  This file proves the corresponding integration-by-parts
identity against interior test functions, first for core fields (a genuine
three-dimensional integration by parts, with all integrability derived from
compact support), and then the statement whose limit passage is required for
the whole carrier. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace KWCSliceWeakDerivative

open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWCSliceJets KWCSliceCarrier
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy KWCPhysicalSlice
open KWStaticKWAlgebra MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

/-- The literal transverse coordinate derivative as a function. -/
def D3 (f : SpatialPoint → ℝ) (axis : Fin 3) : SpatialPoint → ℝ :=
  fun z => spatialCoordDeriv f z axis

theorem D3_eq_fderiv (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (axis : Fin 3) : D3 f axis = fun z => fderiv ℝ f z (spatialCoordinateVector axis) :=
  spatial_coord_eq_fderiv f hf axis

theorem D3_continuous (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (axis : Fin 3) : Continuous (D3 f axis) := by
  rw [D3_eq_fderiv f hf axis]
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem D3_compact (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hc : HasCompactSupport f) (axis : Fin 3) : HasCompactSupport (D3 f axis) := by
  rw [D3_eq_fderiv f hf axis]
  exact hc.fderiv_apply ℝ (spatialCoordinateVector axis)

private theorem compact_mul (f g : SpatialPoint → ℝ) (hc : HasCompactSupport f) :
    HasCompactSupport (fun z => f z * g z) :=
  hc.mono (by intro z hz hzero; exact hz (by simp [hzero]))

/-- **Three-dimensional integration by parts** for smooth compactly supported
functions, with every integrability premise derived rather than supplied. -/
theorem integral_mul_D3 (f g : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (axis : Fin 3) :
    (∫ z, f z * D3 g axis z) = -(∫ z, D3 f axis z * g z) := by
  have h1 : Integrable (fun z => D3 f axis z * g z) :=
    ((D3_continuous f hf axis).mul hg.continuous).integrable_of_hasCompactSupport
      (compact_mul _ _ (D3_compact f hf hfc axis))
  have h2 : Integrable (fun z => f z * D3 g axis z) :=
    (hf.continuous.mul (D3_continuous g hg axis)).integrable_of_hasCompactSupport
      ((D3_compact g hg hgc axis).mono (by intro z hz hzero; exact hz (by simp [hzero])))
  have h3 : Integrable (fun z => f z * g z) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (compact_mul _ _ hfc)
  rw [D3_eq_fderiv f hf axis] at h1 ⊢
  rw [D3_eq_fderiv g hg axis] at h2 ⊢
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (hf.differentiable (by simp)) (hg.differentiable (by simp))

/-- An interior test function: smooth, compactly supported, with support
inside the **open** half-space, so no boundary term can appear. -/
structure InteriorTest where
  fn : SpatialPoint → ℝ
  smooth : ContDiff ℝ (∞ : WithTop ℕ∞) fn
  compact : HasCompactSupport fn
  interior : tsupport fn ⊆ spatialH

theorem test_zero_outside (φ : InteriorTest) {z : SpatialPoint} (hz : z ∉ spatialH) :
    φ.fn z = 0 := by
  by_contra hc
  exact hz (φ.interior (subset_closure hc))

theorem testDeriv_zero_outside (φ : InteriorTest) (axis : Fin 3) {z : SpatialPoint}
    (hz : z ∉ spatialH) : D3 φ.fn axis z = 0 := by
  have hns : z ∉ tsupport φ.fn := fun h => hz (φ.interior h)
  rw [congrFun (D3_eq_fderiv φ.fn φ.smooth axis) z,
    fderiv_of_not_mem_tsupport (𝕜 := ℝ) hns]
  rfl

/-- Restriction to the half-space changes nothing when one factor is an
interior test function. -/
theorem restrict_drop (φ : InteriorTest) (h : SpatialPoint → ℝ) :
    (∫ z, h z * φ.fn z ∂spatialMeasure) = ∫ z, h z * φ.fn z := by
  rw [spatialMeasure]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [test_zero_outside φ hz, mul_zero]

theorem restrict_drop_deriv (φ : InteriorTest) (axis : Fin 3) (h : SpatialPoint → ℝ) :
    (∫ z, h z * D3 φ.fn axis z ∂spatialMeasure) = ∫ z, h z * D3 φ.fn axis z := by
  rw [spatialMeasure]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [testDeriv_zero_outside φ axis hz, mul_zero]

/-- **The integration-by-parts test on the actual compact core.**  The
reconstructed physical value of a core element is tested against the
derivative of an interior test function, and the derivative slot of the same
carrier element appears on the other side, with no boundary term. -/
theorem weak_derivative_core (v : SliceCorrection) (hv : SliceCore v) (i : Slot)
    (axis : Fin 3) (φ : InteriorTest) :
    (∫ z, (physicalCoefficients v z i) * D3 φ.fn axis z ∂spatialMeasure) =
      -(∫ z, (sliceEnergyJet v z (axis.succ, i)) * φ.fn z ∂spatialMeasure) := by
  obtain ⟨hfs, hfc, _⟩ := sliceCoefficient_core v hv i
  have hslot : ∀ z, sliceEnergyJet v z (axis.succ, i) =
      D3 (fun q => sliceCoefficient v q i) axis z := fun z =>
    sliceEnergyJet_derivative v z i axis
  have hval : ∀ z, physicalCoefficients v z i = sliceCoefficient v z i := fun z => rfl
  simp only [hslot, hval]
  rw [restrict_drop_deriv φ axis (fun z => sliceCoefficient v z i),
    restrict_drop φ (fun z => D3 (fun q => sliceCoefficient v q i) axis z)]
  exact integral_mul_D3 _ _ hfs φ.smooth hfc φ.compact axis


/-! ## Passing to the limit: the pairing is continuous on the carrier -/

/-- The `L2` element concentrated in a single jet slot. -/
def slotFun (s : Fin 4 × Slot) (ψ : SpatialPoint → ℝ) : SpatialPoint → SliceJetValue :=
  fun z => (WithLp.equiv 2 _).symm (Pi.single s (ψ z))

@[simp] theorem slotFun_apply (s : Fin 4 × Slot) (ψ : SpatialPoint → ℝ) (z : SpatialPoint)
    (j : Fin 4 × Slot) : slotFun s ψ z j = if j = s then ψ z else 0 := by
  simp only [slotFun]
  exact Pi.single_apply s (ψ z) j

theorem slotFun_continuous (s : Fin 4 × Slot) (ψ : SpatialPoint → ℝ) (hψ : Continuous ψ) :
    Continuous (slotFun s ψ) := by
  apply (PiLp.continuous_equiv_symm 2 _).comp
  apply continuous_pi
  intro j
  by_cases h : j = s
  · subst h
    simpa [Pi.single_apply] using hψ
  · simpa [Pi.single_apply, h] using (continuous_const : Continuous fun _ : SpatialPoint => (0:ℝ))

theorem slotFun_compact (s : Fin 4 × Slot) (ψ : SpatialPoint → ℝ) (hk : HasCompactSupport ψ) :
    HasCompactSupport (slotFun s ψ) := by
  apply hk.mono
  intro z hz hzero
  apply hz
  ext j
  simp [slotFun, hzero]

/-- The single-slot test element of the jet `L2` space. -/
def slotLp (s : Fin 4 × Slot) (ψ : SpatialPoint → ℝ) (hψ : Continuous ψ)
    (hk : HasCompactSupport ψ) : SliceJetL2 :=
  (((slotFun_continuous s ψ hψ).memLp_of_hasCompactSupport
      (slotFun_compact s ψ hk)).mono_measure Measure.restrict_le_self).toLp (slotFun s ψ)

theorem slotLp_represents (s : Fin 4 × Slot) (ψ : SpatialPoint → ℝ) (hψ : Continuous ψ)
    (hk : HasCompactSupport ψ) :
    (fun z => (slotLp s ψ hψ hk) z) =ᵐ[spatialMeasure] slotFun s ψ :=
  MemLp.coeFn_toLp _

theorem inner_slotFun (w : SliceJetValue) (s : Fin 4 × Slot) (ψ : SpatialPoint → ℝ)
    (z : SpatialPoint) : (inner w (slotFun s ψ z) : ℝ) = w s * ψ z := by
  rw [PiLp.inner_apply, Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
  · simp [RCLike.inner_apply, mul_comm]
  · intro b _ hb
    simp [RCLike.inner_apply, hb]

/-- **The pairing of a jet class with a single-slot test element is the
literal slot integral.** -/
theorem inner_slotLp (X : SliceJetL2) (s : Fin 4 × Slot) (ψ : SpatialPoint → ℝ)
    (hψ : Continuous ψ) (hk : HasCompactSupport ψ) :
    (inner X (slotLp s ψ hψ hk) : ℝ) = ∫ z, (X z s) * ψ z ∂spatialMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [slotLp_represents s ψ hψ hk] with z hz
  rw [hz, inner_slotFun]

theorem inner_continuous (W : SliceJetL2) :
    Continuous (fun X : SliceCarrier => (inner ((X : SliceJetL2)) W : ℝ)) := by
  have h : (fun X : SliceCarrier => (inner ((X : SliceJetL2)) W : ℝ)) =
      fun X : SliceCarrier => innerSL ℝ W ((X : SliceJetL2)) := by
    funext X
    exact real_inner_comm _ _
  rw [h]
  exact (innerSL ℝ W).continuous.comp continuous_subtype_val

/-- **The limit passage.**  A pairing that vanishes on every literal compact
core element vanishes on the whole closed carrier; this is the step that lets
the integration-by-parts test survive the closure. -/
theorem pairing_zero_of_core (W : SliceJetL2)
    (hcore : ∀ (v : SliceCorrection) (hv : SliceCore v),
      (inner (((sliceCoreElement v hv) : SliceCarrier) : SliceJetL2) W : ℝ) = 0)
    (X : SliceCarrier) : (inner ((X : SliceJetL2)) W : ℝ) = 0 := by
  obtain ⟨v, hv, hlim⟩ := core_sequence X
  have h1 : Tendsto
      (fun n => (inner (((sliceCoreElement (v n) (hv n)) : SliceCarrier) : SliceJetL2) W : ℝ))
      atTop (𝓝 ((inner ((X : SliceJetL2)) W : ℝ))) :=
    ((inner_continuous W).tendsto X).comp hlim
  have h2 : (fun n => (inner (((sliceCoreElement (v n) (hv n)) : SliceCarrier) : SliceJetL2) W : ℝ))
      = fun _ => (0 : ℝ) := funext fun n => hcore (v n) (hv n)
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds


/-! ## The derivative slots are weak derivatives on the whole carrier -/

/-- Height times the derivative of the test function: the weight the Hardy
slot must be paired against to see the reconstructed physical value. -/
def hardyTestWeight (φ : InteriorTest) (axis : Fin 3) : SpatialPoint → ℝ :=
  fun z => z 2 * D3 φ.fn axis z

theorem hardyTestWeight_continuous (φ : InteriorTest) (axis : Fin 3) :
    Continuous (hardyTestWeight φ axis) :=
  (continuous_apply 2).mul (D3_continuous φ.fn φ.smooth axis)

theorem hardyTestWeight_compact (φ : InteriorTest) (axis : Fin 3) :
    HasCompactSupport (hardyTestWeight φ axis) := by
  apply (D3_compact φ.fn φ.smooth φ.compact axis).mono
  intro z hz hzero
  exact hz (by simp [hardyTestWeight, hzero])

/-- The single test element whose pairing with a carrier class is exactly the
integration-by-parts defect. -/
def weakTest (φ : InteriorTest) (axis : Fin 3) (i : Slot) : SliceJetL2 :=
  slotLp (0, i) (hardyTestWeight φ axis) (hardyTestWeight_continuous φ axis)
      (hardyTestWeight_compact φ axis)
    + slotLp (axis.succ, i) φ.fn φ.smooth.continuous φ.compact

theorem inner_weakTest (X : SliceJetL2) (φ : InteriorTest) (axis : Fin 3) (i : Slot) :
    (inner X (weakTest φ axis i) : ℝ) =
      (∫ z, (X z (0, i)) * hardyTestWeight φ axis z ∂spatialMeasure) +
        ∫ z, (X z (axis.succ, i)) * φ.fn z ∂spatialMeasure := by
  rw [weakTest, inner_add_right, inner_slotLp, inner_slotLp]

theorem weakTest_core_zero (v : SliceCorrection) (hv : SliceCore v) (φ : InteriorTest)
    (axis : Fin 3) (i : Slot) :
    (inner (((sliceCoreElement v hv) : SliceCarrier) : SliceJetL2) (weakTest φ axis i) : ℝ)
      = 0 := by
  rw [inner_weakTest]
  have e1 : (∫ z, ((((sliceCoreElement v hv) : SliceCarrier) : SliceJetL2) z (0, i)) *
        hardyTestWeight φ axis z ∂spatialMeasure) =
      ∫ z, (physicalCoefficients v z i) * D3 φ.fn axis z ∂spatialMeasure := by
    apply integral_congr_ae
    filter_upwards [sliceRepresentative_represents v hv, ae_pos_height_spatial] with z hz hpos
    simp only [sliceCoreElement_val, hz, hardyTestWeight, physicalCoefficients_apply,
      sliceEnergyJet_hardy]
    field_simp
    ring
  have e2 : (∫ z, ((((sliceCoreElement v hv) : SliceCarrier) : SliceJetL2) z (axis.succ, i)) *
        φ.fn z ∂spatialMeasure) =
      ∫ z, (sliceEnergyJet v z (axis.succ, i)) * φ.fn z ∂spatialMeasure := by
    apply integral_congr_ae
    filter_upwards [sliceRepresentative_represents v hv] with z hz
    simp only [sliceCoreElement_val, hz]
  rw [e1, e2, weak_derivative_core v hv i axis φ]
  ring

/-- **The derivative slots of a carrier element are the weak derivatives of
its reconstructed physical value**, tested against every interior test
function.  Proved on the compact core by literal integration by parts, then
carried to the closure by continuity of the `L2` pairing along
`core_sequence`. -/
theorem weak_derivative_carrier (X : SliceCarrier) (i : Slot) (axis : Fin 3)
    (φ : InteriorTest) :
    (∫ z, (physicalValue X z i) * D3 φ.fn axis z ∂spatialMeasure) =
      -(∫ z, ((X : SliceJetL2) z (axis.succ, i)) * φ.fn z ∂spatialMeasure) := by
  have h0 := pairing_zero_of_core (weakTest φ axis i)
    (fun v hv => weakTest_core_zero v hv φ axis i) X
  rw [inner_weakTest] at h0
  have e : (∫ z, ((X : SliceJetL2) z (0, i)) * hardyTestWeight φ axis z ∂spatialMeasure) =
      ∫ z, (physicalValue X z i) * D3 φ.fn axis z ∂spatialMeasure := by
    apply integral_congr_ae
    filter_upwards with z
    simp only [physicalValue, physicalOf, hardyTestWeight, PiLp.smul_apply, hardyFun_apply,
      smul_eq_mul]
    ring
  rw [e] at h0
  linarith


/-! ## Bounded gradient control on the half-ball

Together with `weak_derivative_carrier` and `restrictBall_norm_le` this is the
literal `H¹`-type control of the restricted physical field: the value is in
`L²(K R)` with norm `≤ R‖X‖`, its weak derivatives are the derivative slots,
and those are in `L²(K R)` with norm `≤ ‖X‖`. -/

/-- The 72 transverse derivative slots, Euclidean. -/
abbrev GradientValue := EuclideanSpace ℝ (Fin 3 × Slot)

def gradFun (w : SliceJetValue) : GradientValue :=
  (WithLp.equiv 2 _).symm (fun p : Fin 3 × Slot => w (p.1.succ, p.2))

@[simp] theorem gradFun_apply (w : SliceJetValue) (p : Fin 3 × Slot) :
    gradFun w p = w (p.1.succ, p.2) := rfl

theorem gradFun_norm_le (w : SliceJetValue) : ‖gradFun w‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  have h4 : ∑ j : Fin 4 × Slot, ‖w j‖ ^ 2 =
      ∑ a : Fin 4, ∑ i : Slot, ‖w (a, i)‖ ^ 2 := Fintype.sum_prod_type _
  have h3 : ∑ p : Fin 3 × Slot, ‖gradFun w p‖ ^ 2 =
      ∑ a : Fin 3, ∑ i : Slot, ‖w (a.succ, i)‖ ^ 2 := Fintype.sum_prod_type _
  rw [h3, h4, Fin.sum_univ_succ (f := fun a : Fin 4 => ∑ i : Slot, ‖w (a, i)‖ ^ 2)]
  have hnn : (0 : ℝ) ≤ ∑ i : Slot, ‖w (0, i)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

def gradLinear : SliceJetValue →ₗ[ℝ] GradientValue where
  toFun := gradFun
  map_add' := by intro x y; ext p; simp
  map_smul' := by intro c x; ext p; simp

def gradBlock : SliceJetValue →L[ℝ] GradientValue :=
  gradLinear.mkContinuous 1 (by intro x; simpa using gradFun_norm_le x)

@[simp] theorem gradBlock_apply (w : SliceJetValue) : gradBlock w = gradFun w := rfl

theorem gradBlock_norm_le : ‖gradBlock‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Physical 72-component gradient `L2` on the half-ball. -/
abbrev GradientL2 (R : ℝ) := Lp GradientValue 2 (physicalMeasure R)

/-- **The bounded gradient restriction**: the transverse derivative slots of a
carrier element, restricted to `K R`, with operator norm at most one. -/
def gradientRestrict (R : ℝ) : SliceCarrier →L[ℝ] GradientL2 R :=
  (KWCSliceMultiplier.multiplier (μ := physicalMeasure R) (fun _ : SpatialPoint => gradBlock)
      aestronglyMeasurable_const 1 zero_le_one
      (Filter.Eventually.of_forall (fun _ => gradBlock_norm_le))).comp
    ((restrictL (physicalBall R)).comp carrierInclusion)

theorem gradientRestrict_represents (R : ℝ) (X : SliceCarrier) :
    (fun z => (gradientRestrict R X) z) =ᵐ[physicalMeasure R]
      fun z => gradFun ((X : SliceJetL2) z) := by
  have h1 : (fun z => (gradientRestrict R X) z) =ᵐ[physicalMeasure R]
      fun z => gradBlock
        ((restrictFun (physicalBall R) (carrierInclusion X) : SpatialPoint → SliceJetValue) z) :=
    KWCSliceMultiplier.multiplier_represents (μ := physicalMeasure R)
      (fun _ : SpatialPoint => gradBlock) aestronglyMeasurable_const 1 zero_le_one
      (Filter.Eventually.of_forall (fun _ => gradBlock_norm_le))
      (restrictFun (physicalBall R) (carrierInclusion X))
  have h2 := restrictFun_represents (physicalBall R) (carrierInclusion X)
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2]
  rfl

/-- **The gradient-slot bound**: `‖∇-slots of X on K R‖₂ ≤ ‖X‖`. -/
theorem gradientRestrict_norm_le (R : ℝ) (X : SliceCarrier) :
    ‖gradientRestrict R X‖ ≤ ‖X‖ := by
  have hmul : ‖KWCSliceMultiplier.multiply (μ := physicalMeasure R)
      (fun _ : SpatialPoint => gradBlock) aestronglyMeasurable_const 1
      (Filter.Eventually.of_forall (fun _ => gradBlock_norm_le))
      (restrictL (physicalBall R) (carrierInclusion X))‖ ≤
      1 * ‖restrictL (physicalBall R) (carrierInclusion X)‖ :=
    KWCSliceMultiplier.multiply_norm _ _ 1 zero_le_one _ _
  refine le_trans hmul ?_
  rw [one_mul]
  exact restrictFun_norm_le _ _

/-- **The bounded `H¹`-type control on the half-ball, in one statement.** -/
theorem h1_control_on_ball (R : ℝ) (hR : 0 ≤ R) (X : SliceCarrier) (i : Slot) (axis : Fin 3)
    (φ : InteriorTest) :
    ‖restrictBall R X‖ ≤ R * ‖X‖ ∧ ‖gradientRestrict R X‖ ≤ ‖X‖ ∧
      (∫ z, (physicalValue X z i) * D3 φ.fn axis z ∂spatialMeasure) =
        -(∫ z, ((X : SliceJetL2) z (axis.succ, i)) * φ.fn z ∂spatialMeasure) :=
  ⟨restrictBall_norm_le R hR X, gradientRestrict_norm_le R X,
    weak_derivative_carrier X i axis φ⟩

end KWCSliceWeakDerivative

#print axioms KWCSliceWeakDerivative.integral_mul_D3
#print axioms KWCSliceWeakDerivative.weak_derivative_core
#print axioms KWCSliceWeakDerivative.weak_derivative_carrier
#print axioms KWCSliceWeakDerivative.gradientRestrict_norm_le
#print axioms KWCSliceWeakDerivative.h1_control_on_ball

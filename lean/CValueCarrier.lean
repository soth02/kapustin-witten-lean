import CAngularCarrier

/-! # Second batch: the field-value carrier and uniform radial localization

The accepted first batch realizes the angular **output** space `AngularL2` and the
representative `angularRep`.  The 007 cone-core consumer also needs the underlying
field-**value** space `E` and a map `J : G →L E`.  This module supplies

1. the actual value carrier `ValueL2 = Lp (EuclideanSpace ℝ Slot) 2 σplus` and, for
   every `SliceCore v` and every real radius, its representative `valueRep hv r`, with
   L² membership derived from the accepted Hardy bound on `Splus` (`0 < u₂ ≤ 1`), the
   norm identity with the actual angular integral, and the pointwise/integral bridge
   `‖valueRep‖² ≤ ∫ hardyEnergy ≤ ‖angularRep‖²`;

2. for the same core, a **uniform positive compact radial interval** `[c,d]` outside
   which both `valueRep hv r` and the accepted `angularRep hv r` vanish, derived from
   `core_support_separation` and `polar_support_bounds`; hence `HasCompactSupport` and
   `tsupport ⊆ Ioi 0` for both radial curves.  This is exactly the support part of
   `CoreField`; the smoothness clause (`ContDiff` in the carrier norm) is **not** proved;

3. the joint consumer signature `JointAdmissionSpec J A` (value and angular equations)
   and the still-required radial-derivative identity `RadialDerivativeMatch`, both
   stated and nowhere assumed.

No graph domain `G`, no `J`, `A`, `Γ`, `B`, and no KW operator is constructed.
-/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWValueCarrier

open MeasureTheory Measure Set Metric Finset Filter
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWPhysPolar KWPhysDeriv KWPhysConeEnergy KWConeFubini KWCSliceJets
open KWCorePolarSupport KWCReview008Completion KWCCoreSupport KWCConeEnergy
open KWRegularityImports KWTargetPerturbation KWAngularCarrier
open scoped ContDiff ENNReal Topology InnerProductSpace RealInnerProductSpace

variable {v : SliceCorrection}

/-! ## 1. The value carrier -/

/-- Pointwise field value: the 24 slice coefficients, with the Euclidean (l²) norm. -/
abbrev ValueVec := EuclideanSpace ℝ Slot

/-- **The value carrier** `E`, over the same angular measure as `AngularL2`. -/
abbrev ValueL2 := Lp ValueVec 2 σplus

/-- The radius-`r` value profile of a slice correction. -/
def valueOutput (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) : ValueVec :=
  (WithLp.equiv 2 _).symm (fun s : Slot => sliceCoefficient v (polarR r u) s)

@[simp] theorem valueOutput_apply (r : ℝ) (u : sphere (0 : E3) 1) (s : Slot) :
    valueOutput v r u s = sliceCoefficient v (polarR r u) s := rfl

/-- Faithful pointwise norm: the squared Euclidean norm is the slot sum of squares. -/
theorem valueOutput_norm_sq (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    ‖valueOutput v r u‖ ^ 2 = ∑ s : Slot, (sliceCoefficient v (polarR r u) s) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Real.norm_eq_abs, sq_abs, valueOutput_apply]

/-- On the unit sphere the height coordinate is at most one. -/
theorem sphere_height_le_one (u : sphere (0 : E3) 1) : (u : E3) 2 ≤ 1 := by
  have hsq : ((u : E3) 2) ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun k => ((u : E3) k) ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ 2)).trans_eq (sphere_sq_sum u)
  nlinarith [hsq]

/-- **The cheap bridge.**  On `Splus` the squared value norm is at most the accepted
height-Hardy density, because `0 < u₂ ≤ 1`.  Derived on the sphere, no new estimate. -/
theorem valueOutput_norm_sq_le_hardy (v : SliceCorrection) (r : ℝ) {u : sphere (0 : E3) 1}
    (hu : u ∈ Splus) : ‖valueOutput v r u‖ ^ 2 ≤ hardyEnergy v r u := by
  rw [valueOutput_norm_sq]
  unfold hardyEnergy
  refine Finset.sum_le_sum (fun s _ => ?_)
  have h0 : 0 < (u : E3) 2 := hu
  have h1 : (u : E3) 2 ≤ 1 := sphere_height_le_one u
  have hsq1 : ((u : E3) 2) ^ 2 ≤ 1 := by nlinarith [h0, h1]
  rw [div_pow, le_div_iff₀ (pow_pos h0 2)]
  exact mul_le_of_le_one_right (sq_nonneg _) hsq1

theorem valueOutput_measurable_dir (hv : SliceCore v) (r : ℝ) :
    Measurable (fun u : sphere (0 : E3) 1 => valueOutput v r u) := by
  refine (EuclideanSpace.measurableEquiv _).symm.measurable.comp ?_
  refine measurable_pi_lambda _ (fun s => ?_)
  exact (sliceCoefficient_core v hv s).1.continuous.measurable.comp
    (polarR_continuous_dir r).measurable

/-- **Admission of the value profile.**  L² membership from the Hardy bound alone. -/
theorem valueOutput_memLp (hv : SliceCore v) (r : ℝ) :
    MemLp (valueOutput v r) 2 σplus := by
  obtain ⟨CH, hCH⟩ := hardyEnergy_bound hv
  refine MemLp.of_bound (valueOutput_measurable_dir hv r).aestronglyMeasurable
    (Real.sqrt CH) ?_
  rw [σplus, ae_restrict_iff' measurableSet_Splus]
  refine Eventually.of_forall (fun u hu => ?_)
  have hsq : ‖valueOutput v r u‖ ^ 2 ≤ CH :=
    (valueOutput_norm_sq_le_hardy v r hu).trans (hCH r u hu)
  calc ‖valueOutput v r u‖ = Real.sqrt (‖valueOutput v r u‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt CH := Real.sqrt_le_sqrt hsq

/-- The actual value-carrier element of a core at radius `r`. -/
def valueRep (hv : SliceCore v) (r : ℝ) : ValueL2 :=
  (valueOutput_memLp hv r).toLp (valueOutput v r)

theorem valueRep_represents (hv : SliceCore v) (r : ℝ) :
    (fun u => valueRep hv r u) =ᵐ[σplus] valueOutput v r :=
  (valueOutput_memLp hv r).coeFn_toLp

/-- **Faithful carrier norm.**  The squared `L²` norm of the value representative is
the angular integral of the slot sum of squared coefficients along the ray. -/
theorem norm_valueRep_sq (hv : SliceCore v) (r : ℝ) :
    ‖valueRep hv r‖ ^ 2
      = ∫ u, (∑ s : Slot, (sliceCoefficient v (polarR r u) s) ^ 2) ∂σplus := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ((valueRep_represents hv r).mono (fun u hu => ?_))
  simp only [hu, real_inner_self_eq_norm_sq, valueOutput_norm_sq]

/-! ### Integrability of the two accepted angular densities at a fixed radius -/

theorem hardyEnergy_integrable_dir (hv : SliceCore v) (r : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 => hardyEnergy v r u) σplus := by
  obtain ⟨CH, hCH⟩ := hardyEnergy_bound hv
  have hm : Measurable (fun u : sphere (0 : E3) 1 => hardyEnergy v r u) := by
    unfold hardyEnergy
    exact Finset.measurable_sum _ (fun s _ => (hardyQuot_measurable_dir hv r s).pow_const 2)
  refine memLp_one_iff_integrable.mp (MemLp.of_bound hm.aestronglyMeasurable CH ?_)
  rw [σplus, ae_restrict_iff' measurableSet_Splus]
  refine Eventually.of_forall (fun u hu => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hardyEnergy_nonneg v r u)]
  exact hCH r u hu

theorem tangentialEnergy_integrable_dir (hv : SliceCore v) (r : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 => tangentialEnergy v r u) σplus := by
  obtain ⟨CT, hCT⟩ := tangentialEnergy_bound hv r
  refine memLp_one_iff_integrable.mp (MemLp.of_bound
    (tangentialEnergy_continuous_dir hv r).measurable.aestronglyMeasurable CT ?_)
  refine Eventually.of_forall (fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (tangentialEnergy_nonneg v r u)]
  exact hCT u

/-- **Integral bridge.**  The value norm is dominated by the Hardy part of the angular
energy at the same radius. -/
theorem norm_valueRep_sq_le_hardy (hv : SliceCore v) (r : ℝ) :
    ‖valueRep hv r‖ ^ 2 ≤ ∫ u, hardyEnergy v r u ∂σplus := by
  rw [norm_valueRep_sq]
  refine integral_mono_of_nonneg
    (Eventually.of_forall (fun u => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    (hardyEnergy_integrable_dir hv r) ?_
  rw [σplus, Filter.EventuallyLE, ae_restrict_iff' measurableSet_Splus]
  refine Eventually.of_forall (fun u hu => ?_)
  have h := valueOutput_norm_sq_le_hardy v r hu
  rwa [valueOutput_norm_sq] at h

/-- The value representative never exceeds the accepted angular representative. -/
theorem norm_valueRep_sq_le_angular (hv : SliceCore v) (r : ℝ) :
    ‖valueRep hv r‖ ^ 2 ≤ ‖angularRep hv r‖ ^ 2 := by
  refine (norm_valueRep_sq_le_hardy hv r).trans ?_
  rw [norm_angularRep_sq]
  exact integral_mono_of_nonneg (Eventually.of_forall (fun u => hardyEnergy_nonneg v r u))
    ((tangentialEnergy_integrable_dir hv r).add (hardyEnergy_integrable_dir hv r))
    (Eventually.of_forall (fun u => le_add_of_nonneg_left (tangentialEnergy_nonneg v r u)))

theorem norm_valueRep_le_angular (hv : SliceCore v) (r : ℝ) :
    ‖valueRep hv r‖ ≤ ‖angularRep hv r‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_valueRep_sq_le_angular hv r)

/-! ## 2. Uniform radial localization of both representatives -/

/-- The angular derivative vanishes wherever the transported point is off the
topological support: the differential of a locally-zero function is zero. -/
theorem angularDeriv_eq_zero_of_nmem_tsupport {f : SpatialPoint → ℝ} {r : ℝ}
    {u : sphere (0 : E3) 1} (h : polarR r u ∉ tsupport f) (j : Fin 3) :
    angularDeriv f u r j = 0 := by
  rw [not_mem_tsupport_iff_eventuallyEq] at h
  rw [angularDeriv, h.fderiv_eq, fderiv_zero]
  rfl

/-- Outside the accepted radial interval, no `Splus` ray meets the support. -/
theorem polarR_nmem_tsupport (hv : SliceCore v) {c d δ : ℝ}
    (hb : ∀ z ∈ tsupport (sliceValue v), c ≤ rad z ∧ rad z ≤ d ∧ δ * rad z ≤ z 2)
    {r : ℝ} (hr : r ∉ Icc c d) {u : sphere (0 : E3) 1} (hu : u ∈ Splus) :
    polarR r u ∉ tsupport (sliceValue v) := by
  intro hmem
  have hh : 0 < polarR r u 2 := hv.2.2 hmem
  have hu2 : 0 < (u : E3) 2 := hu
  have hrpos : 0 < r := by
    have : polarR r u 2 = r * (u : E3) 2 := rfl
    rw [this] at hh
    exact pos_of_mul_pos_left hh hu2.le
  obtain ⟨h1, h2, _⟩ := polar_support_bounds v hb hrpos u hmem
  exact hr ⟨h1, h2⟩

theorem valueOutput_eq_zero_of_nmem {r : ℝ} {u : sphere (0 : E3) 1}
    (h : polarR r u ∉ tsupport (sliceValue v)) : valueOutput v r u = 0 := by
  have hsq : ‖valueOutput v r u‖ ^ 2 = 0 := by
    rw [valueOutput_norm_sq]
    refine Finset.sum_eq_zero (fun s _ => ?_)
    rw [image_eq_zero_of_nmem_tsupport (fun hs => h (tsupport_coefficient_subset v s hs))]
    simp
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq)

theorem angularOutput_eq_zero_of_nmem {r : ℝ} {u : sphere (0 : E3) 1}
    (h : polarR r u ∉ tsupport (sliceValue v)) : angularOutput v r u = 0 := by
  have hcoef : ∀ s : Slot, polarR r u ∉ tsupport (fun z => sliceCoefficient v z s) :=
    fun s hs => h (tsupport_coefficient_subset v s hs)
  have ht : tangentialEnergy v r u = 0 := by
    unfold tangentialEnergy
    refine Finset.sum_eq_zero (fun s _ => Finset.sum_eq_zero (fun j _ => ?_))
    rw [angularDeriv_eq_zero_of_nmem_tsupport (hcoef s) j]
    simp
  have hh : hardyEnergy v r u = 0 := by
    unfold hardyEnergy
    refine Finset.sum_eq_zero (fun s _ => ?_)
    rw [image_eq_zero_of_nmem_tsupport (hcoef s)]
    simp
  have hsq : ‖angularOutput v r u‖ ^ 2 = 0 := by
    rw [angularOutput_norm_sq, ht, hh, add_zero]
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq)

/-- **Pointwise localization on `Splus`.**  Off `[c,d]` both profiles vanish at every
upper-hemisphere direction. -/
theorem outputs_eq_zero_of_nmem_Icc (hv : SliceCore v) {c d δ : ℝ}
    (hb : ∀ z ∈ tsupport (sliceValue v), c ≤ rad z ∧ rad z ≤ d ∧ δ * rad z ≤ z 2)
    {r : ℝ} (hr : r ∉ Icc c d) {u : sphere (0 : E3) 1} (hu : u ∈ Splus) :
    valueOutput v r u = 0 ∧ angularOutput v r u = 0 :=
  ⟨valueOutput_eq_zero_of_nmem (polarR_nmem_tsupport hv hb hr hu),
   angularOutput_eq_zero_of_nmem (polarR_nmem_tsupport hv hb hr hu)⟩

/-- **Carrier localization.**  Off `[c,d]` the value representative is the zero element. -/
theorem valueRep_eq_zero (hv : SliceCore v) {c d δ : ℝ}
    (hb : ∀ z ∈ tsupport (sliceValue v), c ≤ rad z ∧ rad z ≤ d ∧ δ * rad z ≤ z 2)
    {r : ℝ} (hr : r ∉ Icc c d) : valueRep hv r = 0 := by
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ((valueRep_represents hv r).trans ?_)
  rw [σplus, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Splus]
  exact Eventually.of_forall (fun u hu => (outputs_eq_zero_of_nmem_Icc hv hb hr hu).1)

/-- **Carrier localization.**  Off `[c,d]` the accepted angular representative is zero. -/
theorem angularRep_eq_zero (hv : SliceCore v) {c d δ : ℝ}
    (hb : ∀ z ∈ tsupport (sliceValue v), c ≤ rad z ∧ rad z ≤ d ∧ δ * rad z ≤ z 2)
    {r : ℝ} (hr : r ∉ Icc c d) : angularRep hv r = 0 := by
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ((angularRep_represents hv r).trans ?_)
  rw [σplus, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Splus]
  exact Eventually.of_forall (fun u hu => (outputs_eq_zero_of_nmem_Icc hv hb hr hu).2)

theorem tsupport_valueRep_subset (hv : SliceCore v) {c d δ : ℝ}
    (hb : ∀ z ∈ tsupport (sliceValue v), c ≤ rad z ∧ rad z ≤ d ∧ δ * rad z ≤ z 2) :
    tsupport (fun r => valueRep hv r) ⊆ Icc c d :=
  closure_minimal (fun r hr => by
    by_contra hn
    exact hr (valueRep_eq_zero hv hb hn)) isClosed_Icc

theorem tsupport_angularRep_subset (hv : SliceCore v) {c d δ : ℝ}
    (hb : ∀ z ∈ tsupport (sliceValue v), c ≤ rad z ∧ rad z ≤ d ∧ δ * rad z ≤ z 2) :
    tsupport (fun r => angularRep hv r) ⊆ Icc c d :=
  closure_minimal (fun r hr => by
    by_contra hn
    exact hr (angularRep_eq_zero hv hb hn)) isClosed_Icc

/-- **The uniform radial interval.**  For every core (the zero field included, through
`core_support_separation`) there is one positive compact interval `[c,d]` outside which
both carrier curves vanish, and both topological supports lie inside it. -/
theorem core_radial_localization (hv : SliceCore v) :
    ∃ c d : ℝ, 0 < c ∧ c < d ∧
      (∀ r : ℝ, r ∉ Icc c d → valueRep hv r = 0 ∧ angularRep hv r = 0) ∧
      tsupport (fun r => valueRep hv r) ⊆ Icc c d ∧
      tsupport (fun r => angularRep hv r) ⊆ Icc c d := by
  obtain ⟨c, d, δ, hc, hcd, _, _, hb⟩ := core_support_separation v hv
  exact ⟨c, d, hc, hcd, fun r hr => ⟨valueRep_eq_zero hv hb hr, angularRep_eq_zero hv hb hr⟩,
    tsupport_valueRep_subset hv hb, tsupport_angularRep_subset hv hb⟩

/-! ### The actual `HasCompactSupport` / `tsupport ⊆ Ioi 0` consequences -/

theorem valueRep_hasCompactSupport (hv : SliceCore v) :
    HasCompactSupport (fun r => valueRep hv r) := by
  obtain ⟨c, d, _, _, _, hV, _⟩ := core_radial_localization hv
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hV

theorem angularRep_hasCompactSupport (hv : SliceCore v) :
    HasCompactSupport (fun r => angularRep hv r) := by
  obtain ⟨c, d, _, _, _, _, hA⟩ := core_radial_localization hv
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hA

theorem tsupport_valueRep_subset_Ioi (hv : SliceCore v) :
    tsupport (fun r => valueRep hv r) ⊆ Ioi (0 : ℝ) := by
  obtain ⟨c, d, hc, _, _, hV, _⟩ := core_radial_localization hv
  exact fun r hr => lt_of_lt_of_le hc (hV hr).1

theorem tsupport_angularRep_subset_Ioi (hv : SliceCore v) :
    tsupport (fun r => angularRep hv r) ⊆ Ioi (0 : ℝ) := by
  obtain ⟨c, d, hc, _, _, _, hA⟩ := core_radial_localization hv
  exact fun r hr => lt_of_lt_of_le hc (hA hr).1

/-- **The support part of `CoreField` is closed; the smoothness part is not.**
`CoreField` is `ContDiff ∧ HasCompactSupport ∧ tsupport ⊆ Ioi 0` (unchanged).  Joint
smoothness of the physical field is not smoothness of `r ↦ angularRep hv r` in the
carrier norm; that clause is the hypothesis here, not a theorem. -/
theorem angularRep_coreField_of_contDiff (hv : SliceCore v)
    (hsmooth : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r => angularRep hv r)) :
    CoreField (fun r => angularRep hv r) :=
  ⟨hsmooth, angularRep_hasCompactSupport hv, tsupport_angularRep_subset_Ioi hv⟩

theorem valueRep_coreField_of_contDiff (hv : SliceCore v)
    (hsmooth : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r => valueRep hv r)) :
    CoreField (fun r => valueRep hv r) :=
  ⟨hsmooth, valueRep_hasCompactSupport hv, tsupport_valueRep_subset_Ioi hv⟩

/-! ## 3. The common-domain consumer signatures (stated, not proved) -/

/-- **Not proved here.**  The joint admission target: one normed domain `G`, a value
map `J : G →L ValueL2` and an angular map `A : G →L AngularL2`, such that every core
has a `CoreField` curve `w` with `J (w r) = valueRep hv r` and `A (w r) = angularRep hv r`
for `r > 0`.  Choosing `G = AngularL2`, `A = id` does not produce a `J` with these
properties; the value projection must be retained. -/
def JointAdmissionSpec (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : G →L[ℝ] ValueL2) (A : G →L[ℝ] AngularL2) : Prop :=
  ∀ v : SliceCorrection, ∀ hv : SliceCore v,
    ∃ w : ℝ → G, CoreField w ∧
      (∀ r : ℝ, 0 < r → J (w r) = valueRep hv r) ∧
      (∀ r : ℝ, 0 < r → A (w r) = angularRep hv r)

/-- The physical radial-derivative profile, pointwise, with the accepted `radialDeriv`. -/
def radialOutput (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) : ValueVec :=
  (WithLp.equiv 2 _).symm (fun s : Slot => radialDeriv (fun q => sliceCoefficient v q s) u r)

@[simp] theorem radialOutput_apply (r : ℝ) (u : sphere (0 : E3) 1) (s : Slot) :
    radialOutput v r u s = radialDeriv (fun q => sliceCoefficient v q s) u r := rfl

/-- The `r²`-weighted squared norm of the radial profile is exactly the accepted
`radialEnergy`, the first group of the cone density. -/
theorem radialOutput_norm_sq (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    r ^ 2 * ‖radialOutput v r u‖ ^ 2 = radialEnergy v r u := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Real.norm_eq_abs, sq_abs, radialOutput_apply, radialEnergy, Finset.mul_sum]

/-- **Not proved here.**  The still-required operator match: the value image of the
derivative of the admitted curve is the physical radial-derivative profile, a.e. on
`Splus`.  Stated without a Lp element for the profile, so it assumes no membership. -/
def RadialDerivativeMatch {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : G →L[ℝ] ValueL2) (w : ℝ → G) (v : SliceCorrection) : Prop :=
  ∀ r : ℝ, 0 < r → (fun u => J (deriv w r) u) =ᵐ[σplus] radialOutput v r

/-- **Consumer plumbing.**  Under the value equation alone, the unweighted value energy
of the admitted curve is the integrated value-carrier norm; it consumes the equation,
it does not prove it. -/
theorem valueEnergy_of_admission {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : G →L[ℝ] ValueL2) (hv : SliceCore v) (w : ℝ → G)
    (hw : ∀ r : ℝ, 0 < r → J (w r) = valueRep hv r) :
    (∫ r in Ioi (0:ℝ), ‖J (w r)‖ ^ 2) = ∫ r in Ioi (0:ℝ), ‖valueRep hv r‖ ^ 2 := by
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  rw [hw r hr]

end KWValueCarrier

#print axioms KWValueCarrier.valueOutput_memLp
#print axioms KWValueCarrier.norm_valueRep_sq
#print axioms KWValueCarrier.norm_valueRep_sq_le_angular
#print axioms KWValueCarrier.core_radial_localization
#print axioms KWValueCarrier.valueRep_hasCompactSupport
#print axioms KWValueCarrier.angularRep_hasCompactSupport
#print axioms KWValueCarrier.angularRep_coreField_of_contDiff
#print axioms KWValueCarrier.radialOutput_norm_sq

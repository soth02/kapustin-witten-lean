import CAngularSmooth

/-! # Fifth batch: the angular output is determined by the physical value profile

The accepted batches supply, for every `SliceCore v` and real radius, the actual value
representative `valueRep hv r : ValueL2` and the actual angular representative
`angularRep hv r : AngularL2`, both over the restricted spherical measure
`σplus = volume.toSphere.restrict Splus`.  This module proves the core well-definedness
obligation named by the plan: **equal value profiles give equal angular outputs**, across
different fields and different sampling radii,

    valueRep hv r = valueRep hw t  →  angularRep hv r = angularRep hw t.

Route, as planned:

1. **From `L²` equality to equality on the open upper hemisphere.**  Equality in `L²(σplus)`
   is a.e. equality of the continuous value profiles.  A nonempty relatively open patch of
   `Splus` has positive `σplus` measure: `σplus` is `volume.toSphere` restricted to the open
   set `Splus`, and `toSphere` of a nonempty open set `s` of the sphere is
   `dim E · volume (Ioo 0 1 • s)`, which contains the nonempty open cone
   `{x ≠ 0 | ‖x‖ < 1, ‖x‖⁻¹ x ∈ s}` of Lebesgue-positive measure.  Full support on the whole
   sphere is neither used nor claimed; the argument is confined to `Splus`.

2. **Tangential derivatives from equality on `Splus`.**  For the accepted projected
   tangent `X = projTangent u e_j` (which is orthogonal to `u`), the normalized curve
   `γ h = ‖u + h X‖⁻¹ • (u + h X)` lies on the sphere, passes through `u` with `γ' 0 = X`, and
   stays in `Splus` near `h = 0`.  Composing the two physical profiles along `r • γ` and
   `t • γ` and applying the chain rule gives derivatives
   `fderiv f (r u) (r X)` and `fderiv g (t u) (t X)` — exactly the accepted `angularDeriv`
   with its two sampling-radius factors — and these agree because the composed functions
   agree near `0`.  No equality of ambient normal derivatives is used or implied.

3. **Hardy slots** are the equal coefficient values divided by the unchanged positive height
   coordinate.  The finite Euclidean slots and the accepted `L²` representatives reassemble.

The relation `CorePair f a` (some positive-radius core snapshot has value `f` and output `a`)
is then single-valued.  Nothing here asserts that this relation is linear, closable, densely
defined, or the KW angular operator `B`; positivity of the radius is carried in the frozen
signature and in `CorePair`, but the pointwise argument does not need it.
-/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularCoreUnique

open MeasureTheory Measure Set Metric Finset Filter
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWPhysPolar KWPhysDeriv KWPhysConeEnergy KWConeFubini KWCSliceJets
open KWCorePolarSupport KWCReview008Completion KWCCoreSupport KWCConeEnergy
open KWRegularityImports KWTargetPerturbation KWAngularCarrier KWValueCarrier KWValueSmooth
open KWAngularSmooth
open scoped ContDiff ENNReal Topology Pointwise InnerProductSpace RealInnerProductSpace

/-! ## 1. Nonempty relatively open patches of the sphere have positive `toSphere` measure -/

theorem isOpen_Splus : IsOpen Splus :=
  isOpen_lt continuous_const ((continuous_apply 2).comp continuous_subtype_val)

/-- **Positivity of `volume.toSphere` on nonempty open subsets of the sphere.**  The set
`Ioo 0 1 • s` contains the nonempty open cone `{x ≠ 0 | ‖x‖ < 1, ‖x‖⁻¹ • x ∈ U}` where
`s = sphere ∩ U`. -/
theorem toSphere_pos_of_isOpen {s : Set (sphere (0 : E3) 1)} (hs : IsOpen s)
    (hne : s.Nonempty) : 0 < (volume : Measure E3).toSphere s := by
  obtain ⟨U, hU, hUs⟩ := isOpen_induced_iff.mp hs
  have himg : ((↑) : sphere (0 : E3) 1 → E3) '' s = sphere (0 : E3) 1 ∩ U := by
    rw [← hUs]; exact Subtype.image_preimage_coe _ _
  let V : Set E3 := ({x | x ≠ 0} ∩ (fun x : E3 => ‖x‖⁻¹ • x) ⁻¹' U) ∩ ball 0 1
  have hVopen : IsOpen V := by
    refine IsOpen.inter ?_ isOpen_ball
    refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ne hU
    exact (continuous_norm.continuousOn.inv₀ (fun x hx => norm_ne_zero_iff.mpr hx)).smul
      continuousOn_id
  have hVsub : V ⊆ Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E3) 1 → E3) '' s) := by
    rintro x ⟨⟨hx0, hxU⟩, hx1⟩
    have hx0' : x ≠ 0 := hx0
    rw [himg]
    refine Set.mem_smul.mpr ⟨‖x‖, ⟨norm_pos_iff.mpr hx0', mem_ball_zero_iff.mp hx1⟩,
      ‖x‖⁻¹ • x, ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0'), hxU⟩, ?_⟩
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0') x
  have hVne : V.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    have hu' : (u : E3) ∈ U := by
      have : (u : E3) ∈ ((↑) : sphere (0 : E3) 1 → E3) '' s := ⟨u, hu, rfl⟩
      rw [himg] at this; exact this.2
    have hnorm : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hhalf : ‖(1 / 2 : ℝ) • (u : E3)‖ = 1 / 2 := by
      rw [norm_smul, hnorm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    refine ⟨(1 / 2 : ℝ) • (u : E3), ⟨⟨?_, ?_⟩, ?_⟩⟩
    · show (1 / 2 : ℝ) • (u : E3) ≠ 0
      intro h
      have := congrArg norm h
      rw [hhalf, norm_zero] at this
      norm_num at this
    · show ‖(1 / 2 : ℝ) • (u : E3)‖⁻¹ • ((1 / 2 : ℝ) • (u : E3)) ∈ U
      rw [hhalf, smul_smul]
      norm_num
      exact hu'
    · rw [mem_ball_zero_iff, hhalf]; norm_num
  rw [Measure.toSphere_apply' _ hs.measurableSet]
  refine ENNReal.mul_pos ?_ ?_
  · rw [finrank_euclideanSpace_fin]; norm_num
  · exact (lt_of_lt_of_le (hVopen.measure_pos volume hVne) (measure_mono hVsub)).ne'

/-- **`σplus`-a.e. equal continuous functions agree at every point of `Splus`.**  Only the
restricted measure is used: the patch `Splus ∩ {φ ≠ ψ}` is open in the sphere. -/
theorem eq_on_Splus_of_ae_eq {F : Type*} [TopologicalSpace F] [T2Space F]
    {φ ψ : sphere (0 : E3) 1 → F} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : φ =ᵐ[σplus] ψ) {u : sphere (0 : E3) 1} (hu : u ∈ Splus) : φ u = ψ u := by
  by_contra hne
  have hopen : IsOpen (Splus ∩ {x | φ x ≠ ψ x}) := isOpen_Splus.inter (isOpen_ne_fun hφ hψ)
  have hpos := toSphere_pos_of_isOpen hopen ⟨u, hu, hne⟩
  have h0 : σplus {x | ¬ φ x = ψ x} = 0 := ae_iff.mp h
  rw [σplus, Measure.restrict_apply' measurableSet_Splus, Set.inter_comm] at h0
  exact hpos.ne' h0

/-! ## 2. Equal value representatives give equal coefficients on `Splus` -/

variable {v w : SliceCorrection}

theorem valueOutput_continuous (hv : SliceCore v) (r : ℝ) : Continuous (valueOutput v r) :=
  (valueCurve hv r).continuous.congr (fun _ => rfl)

/-- **Pointwise value equality on `Splus`** from equality in the actual `ValueL2`. -/
theorem valueOutput_eq_on_Splus (hv : SliceCore v) (hw : SliceCore w) {r t : ℝ}
    (heq : valueRep hv r = valueRep hw t) {u : sphere (0 : E3) 1} (hu : u ∈ Splus) :
    valueOutput v r u = valueOutput w t u := by
  have hae : valueOutput v r =ᵐ[σplus] valueOutput w t := by
    have h1 := valueRep_represents hv r
    have h2 := valueRep_represents hw t
    rw [heq] at h1
    exact h1.symm.trans h2
  exact eq_on_Splus_of_ae_eq (valueOutput_continuous hv r) (valueOutput_continuous hw t) hae hu

theorem coefficient_eq_on_Splus (hv : SliceCore v) (hw : SliceCore w) {r t : ℝ}
    (heq : valueRep hv r = valueRep hw t) {u : sphere (0 : E3) 1} (hu : u ∈ Splus) (s : Slot) :
    sliceCoefficient v (polarR r u) s = sliceCoefficient w (polarR t u) s := by
  have h := congrArg (fun y : ValueVec => y s) (valueOutput_eq_on_Splus hv hw heq hu)
  simpa only [valueOutput_apply] using h

/-! ## 3. Tangential derivatives from equality on `Splus`: the normalized curve -/

theorem inner_eq_sum (y x : E3) : ⟪y, x⟫_ℝ = ∑ i : Fin 3, y i * x i := by
  simp [PiLp.inner_apply, mul_comm]

/-- The accepted projected tangent direction is orthogonal to the base point. -/
theorem inner_projTangent (u : sphere (0 : E3) 1) (x : E3) :
    ⟪(u : E3), projTangent u x⟫_ℝ = 0 := by
  have hnorm : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  unfold projTangent
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, ← inner_eq_sum]
  ring

/-- The normalized curve through `u` in direction `X`: `(u + h X) / ‖u + h X‖`. -/
noncomputable def sphereCurve (u X : E3) (h : ℝ) : E3 := ‖u + h • X‖⁻¹ • (u + h • X)

theorem hasDerivAt_line (u X : E3) : HasDerivAt (fun h : ℝ => u + h • X) X 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add u

theorem sphereCurve_zero (u : sphere (0 : E3) 1) (X : E3) : sphereCurve u X 0 = u := by
  have hnorm : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  simp [sphereCurve, hnorm]

/-- **The curve has velocity `X` at `0`** when `X ⊥ u`: the norm factor is stationary. -/
theorem hasDerivAt_sphereCurve (u : sphere (0 : E3) 1) (X : E3) (hX : ⟪(u : E3), X⟫_ℝ = 0) :
    HasDerivAt (sphereCurve u X) X 0 := by
  have hnorm : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hline := hasDerivAt_line (u : E3) X
  have h0 : (u : E3) + (0 : ℝ) • X ≠ 0 := by
    rw [zero_smul, add_zero]
    exact norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  have hsq := hline.norm_sq
  have hsq0 : ‖(u : E3) + (0 : ℝ) • X‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have hn : HasDerivAt (fun h : ℝ => ‖(u : E3) + h • X‖)
      (2 * ⟪(u : E3) + (0 : ℝ) • X, X⟫_ℝ / (2 * Real.sqrt (‖(u : E3) + (0 : ℝ) • X‖ ^ 2))) 0 :=
    (hsq.sqrt hsq0).congr_of_eventuallyEq
      (Eventually.of_forall (fun h => (Real.sqrt_sq (norm_nonneg _)).symm))
  have hinv := hn.inv (norm_ne_zero_iff.mpr h0)
  refine (hinv.smul hline).congr_deriv ?_
  simp [hnorm, hX]

/-- **Chain rule along the normalized curve.**  The derivative of the physical profile at
sampling radius `r` along `r • γ` is the accepted angular differential with the factor `r`. -/
theorem hasDerivAt_along_sphereCurve {f : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (r : ℝ) (u : sphere (0 : E3) 1) (X : E3) (hX : ⟪(u : E3), X⟫_ℝ = 0) :
    HasDerivAt (fun h => f (coords (r • sphereCurve u X h)))
      (fderiv ℝ f (polarR r u) (coords (r • X))) 0 := by
  have hγ := hasDerivAt_sphereCurve u X hX
  have h1 : HasDerivAt (fun h => coords (r • sphereCurve u X h)) (coords (r • X)) 0 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).hasFDerivAt.comp_hasDerivAt 0
      (hγ.const_smul r)
  have h2 := ((hf.differentiable (by simp) (coords (r • sphereCurve u X 0))).hasFDerivAt
    ).comp_hasDerivAt 0 h1
  rw [sphereCurve_zero] at h2
  exact h2.congr_deriv rfl

/-- **Tangential derivatives are determined by the values on `Splus`**, across radii `r`, `t`:
each side carries its own sampling-radius factor. -/
theorem angularDeriv_eq_of_eqOn_Splus {f g : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) {r t : ℝ}
    (heq : ∀ u : sphere (0 : E3) 1, u ∈ Splus → f (polarR r u) = g (polarR t u))
    {u : sphere (0 : E3) 1} (hu : u ∈ Splus) (j : Fin 3) :
    angularDeriv f u r j = angularDeriv g u t j := by
  set X := projTangent u (EuclideanSpace.single j 1) with hXdef
  have hX : ⟪(u : E3), X⟫_ℝ = 0 := inner_projTangent u _
  have h1 := hasDerivAt_along_sphereCurve hf r u X hX
  have h2 := hasDerivAt_along_sphereCurve hg t u X hX
  have hev : (fun h => g (coords (t • sphereCurve u X h)))
      =ᶠ[𝓝 0] (fun h => f (coords (r • sphereCurve u X h))) := by
    have hγ := hasDerivAt_sphereCurve u X hX
    have hcont : ContinuousAt (fun h => sphereCurve u X h 2) 0 :=
      (continuous_apply 2).continuousAt.comp hγ.continuousAt
    have hpos : 0 < sphereCurve u X 0 2 := by rw [sphereCurve_zero]; exact hu
    have hev1 : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < sphereCurve u X h 2 :=
      Filter.Tendsto.eventually_const_lt hpos hcont
    have hev2 : ∀ᶠ h in 𝓝 (0 : ℝ), (u : E3) + h • X ≠ 0 := by
      refine (hasDerivAt_line (u : E3) X).continuousAt.eventually_ne ?_
      have hnorm : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hu0 : (u : E3) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
      simpa using hu0
    filter_upwards [hev1, hev2] with h hh hne
    have hmem : sphereCurve u X h ∈ sphere (0 : E3) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hne)
    exact (heq ⟨sphereCurve u X h, hmem⟩ hh).symm
  exact h1.unique (h2.congr_of_eventuallyEq hev.symm)

/-! ## 4. The capstone -/

/-- **Pointwise angular equality on `Splus`** from equality of the value representatives:
derivative slots by the chain rule, Hardy slots by division by the same height. -/
theorem angularOutput_eq_on_Splus (hv : SliceCore v) (hw : SliceCore w) {r t : ℝ}
    (heq : valueRep hv r = valueRep hw t) {u : sphere (0 : E3) 1} (hu : u ∈ Splus) :
    angularOutput v r u = angularOutput w t u := by
  refine PiLp.ext (fun i => ?_)
  rcases i with ⟨s, j⟩ | s
  · rw [angularOutput_inl, angularOutput_inl]
    exact angularDeriv_eq_of_eqOn_Splus (sliceCoefficient_core v hv s).1
      (sliceCoefficient_core w hw s).1 (fun u' hu' => coefficient_eq_on_Splus hv hw heq hu' s) hu j
  · rw [angularOutput_inr, angularOutput_inr, coefficient_eq_on_Splus hv hw heq hu s]

/-- The general form, every real radius: the pointwise argument needs no positivity. -/
theorem angularRep_eq_of_valueRep_eq_any (hv : SliceCore v) (hw : SliceCore w) {r t : ℝ}
    (heq : valueRep hv r = valueRep hw t) : angularRep hv r = angularRep hw t := by
  have hae : angularOutput v r =ᵐ[σplus] angularOutput w t := by
    rw [σplus, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Splus]
    exact Eventually.of_forall (fun u hu => angularOutput_eq_on_Splus hv hw heq hu)
  exact Lp.ext ((angularRep_represents hv r).trans (hae.trans (angularRep_represents hw t).symm))

set_option linter.unusedVariables false in
/-- **Frozen consumer.**  Positive sampling radii `hr`, `ht` are part of the frozen signature;
they are not needed by the proof (see `angularRep_eq_of_valueRep_eq_any`), so the unused-
variable linter is silenced for this declaration only. -/
theorem angularRep_eq_of_valueRep_eq (hv : SliceCore v) (hw : SliceCore w)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (heq : valueRep hv r = valueRep hw t) :
    angularRep hv r = angularRep hw t :=
  angularRep_eq_of_valueRep_eq_any hv hw heq

/-! ## 5. The intended consumer: the core value/output relation is single-valued -/

/-- `CorePair f a`: some actual positive-radius core snapshot has value profile `f` and
angular output `a`.  A relation only — not claimed linear, closed, densely defined, or `B`. -/
def CorePair (f : ValueL2) (a : AngularL2) : Prop :=
  ∃ (v : SliceCorrection) (hv : SliceCore v) (r : ℝ), 0 < r ∧ valueRep hv r = f ∧ angularRep hv r = a

theorem corePair_of_core (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    CorePair (valueRep hv r) (angularRep hv r) := ⟨v, hv, r, hr, rfl, rfl⟩

/-- **Single-valuedness of the core relation**, derived from the capstone. -/
theorem CorePair.unique {f : ValueL2} {a b : AngularL2} (ha : CorePair f a) (hb : CorePair f b) :
    a = b := by
  obtain ⟨v, hv, r, hr, hvf, hva⟩ := ha
  obtain ⟨w, hw, t, ht, hwf, hwb⟩ := hb
  rw [← hva, ← hwb]
  exact angularRep_eq_of_valueRep_eq hv hw hr ht (hvf.trans hwf.symm)

end KWAngularCoreUnique

#print axioms KWAngularCoreUnique.toSphere_pos_of_isOpen
#print axioms KWAngularCoreUnique.eq_on_Splus_of_ae_eq
#print axioms KWAngularCoreUnique.hasDerivAt_sphereCurve
#print axioms KWAngularCoreUnique.hasDerivAt_along_sphereCurve
#print axioms KWAngularCoreUnique.angularDeriv_eq_of_eqOn_Splus
#print axioms KWAngularCoreUnique.angularOutput_eq_on_Splus
#print axioms KWAngularCoreUnique.angularRep_eq_of_valueRep_eq
#print axioms KWAngularCoreUnique.CorePair.unique

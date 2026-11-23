import A3SliceCore
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Contract C4 (review 109): weak gradients on an open set of the spatial
slice `SpatialPoint = Fin 3 → ℝ`, stated by integrals against smooth compactly
supported test fields (there is no distribution type at the pin).

Value type: REAL.  `SliceCorrection` has 24 real components (review 109 D1);
the predicates below are stated for one real component.  The complex (C^24)
form of 086 C3 is obtained by applying them to real and imaginary parts
separately (complexification transfer: a complex field has weak gradient
`g₁ + i g₂` iff its real and imaginary parts have weak gradients `g₁`, `g₂`);
that transfer is named here, not proved. -/
noncomputable section
namespace KWE3WeakForm122
open KWStaticKWAlgebra KWA3StaticSlices KWA3SliceCore MeasureTheory Set
open scoped ContDiff

/-- Scalar test field on `Ω`: C^∞, compact support, `tsupport ⊆ Ω`. -/
def IsTestOn (Ω : Set SpatialPoint) (φ : SpatialPoint → ℝ) : Prop :=
  ContDiff ℝ (∞ : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `g` is the weak gradient of `f` on `Ω`:
`∫ f ∂ᵢφ = -∫ gᵢ φ` for every test field `φ` on `Ω` and every axis `i`,
with `f` and each `gᵢ` locally integrable on `Ω`. -/
def WeakGrad (Ω : Set SpatialPoint) (f : SpatialPoint → ℝ)
    (g : Fin 3 → SpatialPoint → ℝ) : Prop :=
  LocallyIntegrableOn f Ω ∧ (∀ i, LocallyIntegrableOn (g i) Ω) ∧
  ∀ φ : SpatialPoint → ℝ, IsTestOn Ω φ → ∀ i : Fin 3,
    (∫ z, f z * spatialCoordDeriv φ z i) = -(∫ z, g i z * φ z)

/-- `f ∈ H¹(Ω)`: `f` and a weak gradient of it are in `L²(Ω)`. -/
def HasH1On (Ω : Set SpatialPoint) (f : SpatialPoint → ℝ) : Prop :=
  MemLp f 2 (volume.restrict Ω) ∧
  ∃ g : Fin 3 → SpatialPoint → ℝ,
    (∀ i, MemLp (g i) 2 (volume.restrict Ω)) ∧ WeakGrad Ω f g

/-- `f` has a representative that is C^∞ on `Ω`. -/
def HasSmoothRep (Ω : Set SpatialPoint) (f : SpatialPoint → ℝ) : Prop :=
  ∃ h : SpatialPoint → ℝ, ContDiffOn ℝ (∞ : WithTop ℕ∞) h Ω ∧
    f =ᵐ[volume.restrict Ω] h

/-- One of the 24 real components of a slice correction. -/
noncomputable def sliceComponent (v : SliceCorrection) (c : Fin 2 × Fin 4 × Fin 3)
    (z : SpatialPoint) : ℝ :=
  if c.1 = 0 then v.1 z c.2.1 c.2.2 else v.2 z c.2.1 c.2.2

/-- Anchor to the corpus core: every real component of a `SliceCore` field
is a test field on the corpus half-space `spatialH`. -/
theorem sliceCore_component_test (v : SliceCorrection) (hv : SliceCore v)
    (c : Fin 2 × Fin 4 × Fin 3) : IsTestOn spatialH (sliceComponent v c) := by
  have ht : tsupport (sliceComponent v c) ⊆ tsupport (sliceValue v) := by
    apply closure_mono
    intro z hz h0
    apply hz
    have ha := congrArg (fun w : Fields × Fields => w.1 c.2.1 c.2.2) h0
    have hb := congrArg (fun w : Fields × Fields => w.2 c.2.1 c.2.2) h0
    simp only [sliceValue, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero] at ha hb
    unfold sliceComponent; split <;> assumption
  refine ⟨?_, hv.2.1.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hv.2.2⟩
  have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => v.1 z) := hv.1.fst
  have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => v.2 z) := hv.1.snd
  unfold sliceComponent
  by_cases hc : c.1 = 0
  · simp only [hc, if_true]
    exact (contDiff_pi.mp ((contDiff_pi.mp h1) c.2.1)) c.2.2
  · simp only [hc, if_false]
    exact (contDiff_pi.mp ((contDiff_pi.mp h2) c.2.1)) c.2.2

/-- The corpus coordinate derivative is the Fréchet derivative along `eᵢ`. -/
theorem spatialCoordDeriv_eq_fderiv (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (i : Fin 3) :
    (fun z => spatialCoordDeriv f z i) =
      fun z => fderiv ℝ f z (Pi.single i (1 : ℝ)) := by
  funext z
  have hl : HasDerivAt (fun t : ℝ => Function.update z i t)
      (Pi.single i (1 : ℝ)) (z i) := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj : j = i
    · subst j; simpa using hasDerivAt_id (z i)
    · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using
        hasDerivAt_const (z i) (z j)
  exact ((hf.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq
    (z i) hl (by simp)).deriv

theorem spatialCoordDeriv_smooth (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (i : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => spatialCoordDeriv f z i) := by
  rw [spatialCoordDeriv_eq_fderiv f hf i]
  exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

/-- Integration by parts of a smooth field (no support condition) against a
test field: compact-support integrability is derived, not supplied. -/
theorem integral_mul_spatialCoordDeriv (f φ : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (i : Fin 3) :
    (∫ z, f z * spatialCoordDeriv φ z i) =
      -(∫ z, spatialCoordDeriv f z i * φ z) := by
  have ef := spatialCoordDeriv_eq_fderiv f hf i
  have eφ := spatialCoordDeriv_eq_fderiv φ hφ i
  have hdf := spatialCoordDeriv_smooth f hf i
  have hdφ := spatialCoordDeriv_smooth φ hφ i
  rw [ef] at hdf
  rw [eφ] at hdφ
  have hdφc : HasCompactSupport (fun z => fderiv ℝ φ z (Pi.single i (1 : ℝ))) :=
    hφc.fderiv_apply ℝ (Pi.single i (1 : ℝ))
  have h1 : Integrable (fun z => fderiv ℝ f z (Pi.single i (1 : ℝ)) * φ z) :=
    (hdf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have h2 : Integrable (fun z => f z * fderiv ℝ φ z (Pi.single i (1 : ℝ))) :=
    (hf.continuous.mul hdφ.continuous).integrable_of_hasCompactSupport hdφc.mul_left
  have h3 : Integrable (fun z => f z * φ z) :=
    (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (hf.differentiable (by simp)) (hφ.differentiable (by simp))
  have ef' := congrFun ef
  have eφ' := congrFun eφ
  simp only at ef' eφ'
  simp only [ef', eφ']
  exact key

/-- Exported (a): a smooth field satisfies `WeakGrad` on any set with its
classical (corpus) coordinate gradient. -/
theorem smooth_weakGrad (Ω : Set SpatialPoint) (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    WeakGrad Ω f (fun i z => spatialCoordDeriv f z i) := by
  refine ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn Ω,
    fun i => (spatialCoordDeriv_smooth f hf i).continuous.locallyIntegrable.locallyIntegrableOn Ω,
    ?_⟩
  intro φ hφ i
  exact integral_mul_spatialCoordDeriv f φ hf hφ.1 hφ.2.1 i

/-- Exported (a'): every real component of a `SliceCore` field satisfies
`WeakGrad` on `spatialH` with its classical gradient. -/
theorem sliceCore_weakGrad (v : SliceCorrection) (hv : SliceCore v)
    (c : Fin 2 × Fin 4 × Fin 3) :
    WeakGrad spatialH (sliceComponent v c)
      (fun i z => spatialCoordDeriv (sliceComponent v c) z i) :=
  smooth_weakGrad spatialH _ (sliceCore_component_test v hv c).1

/-- A locally integrable function on `Ω` times a test field on `Ω` is integrable. -/
theorem integrable_mul_test (Ω : Set SpatialPoint) (h φ : SpatialPoint → ℝ)
    (hh : LocallyIntegrableOn h Ω) (hφ : IsTestOn Ω φ) :
    Integrable (fun z => h z * φ z) := by
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have hI : IntegrableOn h (tsupport φ) := hh.integrableOn_compact_subset hφ.2.2 hK
  have hI2 : IntegrableOn (fun z => h z * φ z) (tsupport φ) :=
    hI.mul_continuousOn hφ.1.continuous.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hI2
  intro z hz
  apply subset_tsupport
  intro h0
  exact hz (by simp [h0])

/-- Exported (b): weak gradients on an open set are unique almost everywhere. -/
theorem weakGrad_unique (Ω : Set SpatialPoint) (hΩ : IsOpen Ω)
    (f : SpatialPoint → ℝ) (g g' : Fin 3 → SpatialPoint → ℝ)
    (hg : WeakGrad Ω f g) (hg' : WeakGrad Ω f g') (i : Fin 3) :
    g i =ᵐ[volume.restrict Ω] g' i := by
  have hloc : LocallyIntegrableOn (fun z => g i z - g' i z) Ω :=
    (hg.2.1 i).sub (hg'.2.1 i)
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    (fun φ hφ hφc hφs => by
      have ht : IsTestOn Ω φ := ⟨hφ, hφc, hφs⟩
      have e1 := hg.2.2 φ ht i
      have e2 := hg'.2.2 φ ht i
      have i1 := integrable_mul_test Ω (g i) φ (hg.2.1 i) ht
      have i2 := integrable_mul_test Ω (g' i) φ (hg'.2.1 i) ht
      have hs : (∫ z, g i z * φ z) = ∫ z, g' i z * φ z := by linarith
      have : (fun z => φ z • (g i z - g' i z)) =
          fun z => g i z * φ z - g' i z * φ z := by
        funext z; simp only [smul_eq_mul]; ring
      rw [this, integral_sub i1 i2, hs, sub_self])
  rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [hz] with z hz' hzΩ
  exact sub_eq_zero.mp (hz' hzΩ)

/-- Embedding of one real value as the `(0,0,0)` component of a slice value. -/
def embedComponent : ℝ →L[ℝ] Fields × Fields :=
  (ContinuousLinearMap.inl ℝ Fields Fields).comp
    ((ContinuousLinearMap.single ℝ (fun _ : Fin 4 => Vec) 0).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 0))

/-- The slice correction whose only nonzero component `(0,0,0)` is `φ`. -/
def testSlice (φ : SpatialPoint → ℝ) : SliceCorrection :=
  (fun z => (embedComponent (φ z)).1, fun z => (embedComponent (φ z)).2)

/-- Anchor, converse direction: every test field on `spatialH` is a real
component of a `SliceCore` field, so the test class of `WeakGrad spatialH`
is exactly the class of real components of `SliceCore` fields. -/
theorem test_is_sliceCore_component (φ : SpatialPoint → ℝ)
    (hφ : IsTestOn spatialH φ) :
    SliceCore (testSlice φ) ∧ sliceComponent (testSlice φ) (0, 0, 0) = φ := by
  have hv : sliceValue (testSlice φ) = fun z => embedComponent (φ z) := by
    funext z; rfl
  have h0 : embedComponent 0 = 0 := map_zero _
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hv]; exact embedComponent.contDiff.comp hφ.1
  · rw [hv]; exact hφ.2.1.comp_left h0
  · rw [hv]
    refine (closure_mono ?_).trans hφ.2.2
    intro z hz hφz
    exact hz (by simp only [hφz, h0])
  · funext z
    simp [sliceComponent, testSlice, embedComponent]

/-- Exported: the C4 package.  (a) every real component of a `SliceCore`
field has its classical corpus gradient as weak gradient on `spatialH`;
(b) weak gradients on any open set are unique almost everywhere. -/
theorem c4_weak_form :
    (∀ (v : SliceCorrection), SliceCore v → ∀ c : Fin 2 × Fin 4 × Fin 3,
      WeakGrad spatialH (sliceComponent v c)
        (fun i z => spatialCoordDeriv (sliceComponent v c) z i)) ∧
    (∀ (Ω : Set SpatialPoint), IsOpen Ω → ∀ (f : SpatialPoint → ℝ)
      (g g' : Fin 3 → SpatialPoint → ℝ), WeakGrad Ω f g → WeakGrad Ω f g' →
        ∀ i : Fin 3, g i =ᵐ[volume.restrict Ω] g' i) :=
  ⟨sliceCore_weakGrad, weakGrad_unique⟩

/-- Non-vacuity of `HasH1On` (additive after the stamp): a smooth compactly
supported field is in `H¹(Ω)` for every `Ω`, with its classical gradient. -/
theorem smooth_compact_hasH1On (Ω : Set SpatialPoint) (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hc : HasCompactSupport f) :
    HasH1On Ω f := by
  refine ⟨(hf.continuous.memLp_of_hasCompactSupport hc).restrict Ω,
    fun i z => spatialCoordDeriv f z i, fun i => ?_, smooth_weakGrad Ω f hf⟩
  have hdc : HasCompactSupport (fun z => spatialCoordDeriv f z i) := by
    rw [spatialCoordDeriv_eq_fderiv f hf i]
    exact hc.fderiv_apply ℝ (Pi.single i (1 : ℝ))
  exact ((spatialCoordDeriv_smooth f hf i).continuous.memLp_of_hasCompactSupport hdc).restrict Ω

/-- Non-vacuity of `HasSmoothRep` (additive after the stamp). -/
theorem smooth_hasSmoothRep (Ω : Set SpatialPoint) (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) : HasSmoothRep Ω f :=
  ⟨f, hf.contDiffOn, Filter.EventuallyEq.rfl⟩

/-- Every real component of a `SliceCore` field is in `H¹(spatialH)` and has a
smooth representative there. -/
theorem sliceCore_hasH1On_smoothRep (v : SliceCorrection) (hv : SliceCore v)
    (c : Fin 2 × Fin 4 × Fin 3) :
    HasH1On spatialH (sliceComponent v c) ∧ HasSmoothRep spatialH (sliceComponent v c) :=
  ⟨smooth_compact_hasH1On spatialH _ (sliceCore_component_test v hv c).1
      (sliceCore_component_test v hv c).2.1,
   smooth_hasSmoothRep spatialH _ (sliceCore_component_test v hv c).1⟩

end KWE3WeakForm122

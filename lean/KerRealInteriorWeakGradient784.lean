import E3WeakGrad186

/-! Local smoothness suffices for the actual distributional derivative,
although the supplied scalar function is arbitrary off the open half-space. -/
set_option autoImplicit false
noncomputable section
namespace KerRealInteriorWeakGradient784
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWE3WeakForm122
open MeasureTheory Filter Set
open scoped ContDiff Topology

theorem coordinate_eq_fderiv_at (f : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 3)
    (hf : DifferentiableAt ℝ f z) :
    spatialCoordDeriv f z j = fderiv ℝ f z (Pi.single j (1 : ℝ)) := by
  have hl : HasDerivAt (fun t : ℝ => Function.update z j t)
      (Pi.single j (1 : ℝ)) (z j) := by
    apply hasDerivAt_pi.mpr
    intro k
    by_cases hk : k = j
    · subst k; simpa using hasDerivAt_id (z j)
    · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using
        hasDerivAt_const (z j) (z k)
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq (z j) hl (by simp)).deriv

theorem derivative_smoothOn (f : SpatialPoint → ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (j : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => spatialCoordDeriv f z j) spatialH := by
  have ho := KWE3WeakGrad186.spatialH_isOpen
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hf).2
  apply (hd.clm_apply contDiffOn_const).congr
  intro z hz
  exact coordinate_eq_fderiv_at f z j
    ((hf.differentiableOn (by simp) z hz).differentiableAt (ho.mem_nhds hz))

theorem mul_test_smooth (f φ : SpatialPoint → ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (hφ : IsTestOn spatialH φ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => f z * φ z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport φ
  · exact ((hf z (hφ.2.2 hz)).contDiffAt
      (KWE3WeakGrad186.spatialH_isOpen.mem_nhds (hφ.2.2 hz))).mul hφ.1.contDiffAt
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hz] with q hq
    change φ q = 0 at hq
    simp [hq]

theorem derivative_zero_off_support (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (z : SpatialPoint)
    (hz : z ∉ tsupport f) (j : Fin 3) : spatialCoordDeriv f z j = 0 := by
  rw [coordinate_eq_fderiv_at f z j (hf.differentiable (by simp) z)]
  have he : fderiv ℝ f z = 0 := by
    by_contra hne
    exact hz (support_fderiv_subset ℝ hne)
  rw [he]
  rfl

theorem product_rule_test (f φ : SpatialPoint → ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (hφ : IsTestOn spatialH φ)
    (z : SpatialPoint) (j : Fin 3) :
    spatialCoordDeriv (fun q => f q * φ q) z j =
      spatialCoordDeriv f z j * φ z + f z * spatialCoordDeriv φ z j := by
  have hp := mul_test_smooth f φ hf hφ
  by_cases hz : z ∈ tsupport φ
  · have hfd : DifferentiableAt ℝ f z :=
      ((hf.differentiableOn (by simp)) z (hφ.2.2 hz)).differentiableAt
        (KWE3WeakGrad186.spatialH_isOpen.mem_nhds (hφ.2.2 hz))
    have hpd := hφ.1.differentiable (by simp) z
    rw [coordinate_eq_fderiv_at _ z j (hfd.mul hpd),
      coordinate_eq_fderiv_at _ z j hfd, coordinate_eq_fderiv_at _ z j hpd,
      fderiv_mul hfd hpd]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · have hzprod : z ∉ tsupport (fun q => f q * φ q) := by
      exact fun h => hz (tsupport_mul_subset_right h)
    rw [derivative_zero_off_support _ hp z hzprod j,
      derivative_zero_off_support _ hφ.1 z hz j,
      image_eq_zero_of_nmem_tsupport hz]
    simp

/-- Ordinary smoothness inside H yields the same weak derivative convention as
accepted186, including local integrability and the negative integration-by-parts sign. -/
theorem smoothOn_weakGrad (f : SpatialPoint → ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    WeakGrad spatialH f (fun j z => spatialCoordDeriv f z j) := by
  have ho := KWE3WeakGrad186.spatialH_isOpen
  refine ⟨hf.continuousOn.locallyIntegrableOn ho.measurableSet,
    fun j => (derivative_smoothOn f hf j).continuousOn.locallyIntegrableOn ho.measurableSet, ?_⟩
  intro φ hφ j
  have hp := mul_test_smooth f φ hf hφ
  have hpc : HasCompactSupport (fun z => f z * φ z) := hφ.2.1.mul_left
  have hdφ : IsTestOn spatialH (fun z => spatialCoordDeriv φ z j) := by
    refine ⟨spatialCoordDeriv_smooth φ hφ.1 j,
      KWE3WeakGrad186.dtest_hasCompactSupport φ hφ j, ?_⟩
    have ht : tsupport (fun z => spatialCoordDeriv φ z j) ⊆ tsupport φ := by
      apply closure_minimal ?_ (isClosed_tsupport φ)
      intro z hz
      by_contra hnot
      exact hz (derivative_zero_off_support φ hφ.1 z hnot j)
    exact ht.trans hφ.2.2
  have hfφ : Integrable (fun z => f z * spatialCoordDeriv φ z j) :=
    (mul_test_smooth f _ hf hdφ).continuous.integrable_of_hasCompactSupport hdφ.2.1.mul_left
  have hdp : Integrable (fun z => spatialCoordDeriv (fun q => f q * φ q) z j) :=
    (spatialCoordDeriv_smooth _ hp j).continuous.integrable_of_hasCompactSupport
      (by rw [spatialCoordDeriv_eq_fderiv _ hp j]; exact hpc.fderiv_apply ℝ _)
  have hdfφ : Integrable (fun z => spatialCoordDeriv f z j * φ z) := by
    convert hdp.sub hfφ using 1
    funext z
    simp only [Pi.sub_apply]
    rw [product_rule_test f φ hf hφ z j]
    ring
  have hi := integral_mul_spatialCoordDeriv (fun _ : SpatialPoint => (1 : ℝ))
    (fun z => f z * φ z) contDiff_const hp hpc j
  have hz : (∫ z, spatialCoordDeriv (fun q => f q * φ q) z j) = 0 := by
    simpa [spatialCoordDeriv] using hi
  have he : (fun z => spatialCoordDeriv (fun q => f q * φ q) z j) =
      (fun z => spatialCoordDeriv f z j * φ z + f z * spatialCoordDeriv φ z j) :=
    funext (fun z => product_rule_test f φ hf hφ z j)
  rw [he, integral_add hdfφ hfφ] at hz
  linarith
/-- Changing the value representative on a restricted-volume null set preserves
the weak gradient. Compact tests remove the complement of H in the integrals. -/
theorem weakGrad_congr (f g : SpatialPoint → ℝ) (D : Fin 3 → SpatialPoint → ℝ)
    (hf : WeakGrad spatialH f D) (he : f =ᵐ[spatialMeasure] g) :
    WeakGrad spatialH g D := by
  refine ⟨KWE3WeakGrad186.locInt_congr f g hf.1 he, hf.2.1, ?_⟩
  intro φ hφ j
  rw [KWE3WeakGrad186.integral_eq_sm (fun z => g z * spatialCoordDeriv φ z j)
    (fun z hz => by dsimp only; rw [KWE3WeakGrad186.dtest_zero_off φ hφ j z hz, mul_zero])]
  have hp := hf.2.2 φ hφ j
  rw [KWE3WeakGrad186.integral_eq_sm (fun z => f z * spatialCoordDeriv φ z j)
    (fun z hz => by dsimp only; rw [KWE3WeakGrad186.dtest_zero_off φ hφ j z hz, mul_zero])] at hp
  rw [← hp]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz]

end KerRealInteriorWeakGradient784

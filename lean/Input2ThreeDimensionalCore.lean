import Input1UnconditionalCoercivity
open KWTargetApproximation KWMinimumTarget KWE3HExt146 KWCoreLowerBoundTyped161
open KWA3StaticSlices KWA3SliceCore KWA3SliceEnergy KWA3SliceMeasure KWE3JetCarrier121 MeasureTheory
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

/-- The already proved kernel theorem and the original compact-error estimate imply the
coercive bound directly in three spatial dimensions, including the 24 inverse-height slots. -/
theorem spatial_coercive (d : Data) (hd : ValidData d) (hs : ScalarData d) :
    ∃ c : ℝ, 0≤c ∧ ∀ (v : SliceCorrection) (hv : SliceCore v),
      ∃ h : MemLp (Hpt d v) 2 spatialMeasure,
        ‖coreElement v hv‖≤c*‖h.toLp (Hpt d v)‖ := by
  obtain ⟨C,hB⟩ := KWCoreHBound189.hBound_actual d hd hs
  have hsel := Input1GuardedEndpointHsymHrk1181.hsel_of_guarded_coreT1181 d
    (KWCoreTFromStepC3OnS705.coreT_of_scalarData d)
  have hker := Input1KernelAssembly.kernel_eq_bot Input1Unconditional.interior_regularity
    Input1Unconditional.spectral_exclusion d hd hs C hB
  obtain ⟨c,hc,h⟩ := Input1GuardedPeetre1103.h088_guarded_of_hsel d hsel hd hs C hB hker
  refine ⟨c,hc,fun v hv => ?_⟩
  obtain ⟨hm,_⟩ := hB.2 v hv
  exact ⟨hm,by simpa only [KWCoreTFromStepC3OnS705.stepHact_onS d C hB v hv hm] using h (coreElement v hv)⟩

theorem spatial_energy (d : Data) (hd : ValidData d) (hs : ScalarData d) :
    ∃ c : ℝ, 0≤c ∧ ∀ (v : SliceCorrection) (_hv : SliceCore v),
      ∃ h : MemLp (Hpt d v) 2 spatialMeasure,
        (∫ z,spatialDensity v z ∂spatialMeasure)≤c^2*‖h.toLp (Hpt d v)‖^2 := by
  obtain ⟨c,hc,h⟩ := spatial_coercive d hd hs
  refine ⟨c,hc,fun v hv => ?_⟩
  obtain ⟨hm,he⟩ := h v hv
  refine ⟨hm,?_⟩
  rw [←coreElement_norm_sq,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) he 2

end Input2AngularGraph

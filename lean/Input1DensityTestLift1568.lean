import Input1CompactTestLiftConsumer1566
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace Input1DensityTestLift1568
open KWKerRealSourceBindCore717 Input1UpperGraphGeometry1547

/-- Ambient coordinate multiplication preserves the original, strict-upper Core. -/
theorem tau_smul_isCore (φ : Core) : IsCore (fun p => tau p • φ.val p) := by
  obtain ⟨G, hG, htrace⟩ := φ.property.1
  refine ⟨⟨fun q : Space => q 2 • G q, ?_, ?_⟩,
    HasCompactSupport.of_compactSpace _, ?_⟩
  · exact (show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)).contDiff.smul hG
  · intro p
    change p.val 2 • G p.val = tau p • φ.val p
    rw [htrace]
    rfl
  · exact (tsupport_smul_subset_right tau φ.val).trans φ.property.2.2

/-- Inverse-area-density realization; the four accepted test binders are unchanged. -/
theorem density_test_lift (F : E → V) (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ B) :
    ∃ φ : Core, ∀ z : B, φ.val (graph z) = height z.val • F z.val := by
  obtain ⟨φ, hφ⟩ := Input1CompactTestLift1566.compact_test_lift F hF hc hs
  refine ⟨⟨fun p => tau p • φ.val p, tau_smul_isCore φ⟩, ?_⟩
  intro z
  change tau (graph z) • φ.val (graph z) = _
  rw [hφ]
  rfl
end Input1DensityTestLift1568

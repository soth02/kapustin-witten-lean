import CPhysOriginalFourierRadialEuler093
set_option autoImplicit false
open scoped ContDiff
namespace RDEApplication093
open CPhysOriginalFourierRadialEuler093

/-- The legal pole height `h = 1` of `Height = Ioc 0 1`. -/
noncomputable def poleHeight : KWCPhys363.Height := ⟨1, by norm_num, le_refl 1⟩

/-- Consumer dictionary form, for every original datum, signed mode, log-radius
and height (pole included): the literal `radialDeriv` is the derivative of the
original profile curve, and it is attained (`HasDerivAt`). Both RDE declarations
are instantiated directly. -/
theorem radialDeriv_dictionary
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (h : KWCPhys363.Height) :
    HasDerivAt (fun u : ℝ => KWCPhys363.prof v n u h)
      (KWCPhys363.radialDeriv v n t (h : ℝ)) t := by
  have h1 := original_profile_hasDerivAt_radial_euler v hv n t h
  have h2 := original_radialDeriv_eq_euler v hv n t h
  dsimp only at h1 h2
  rw [h2]
  exact h1

/-- Arbitrary original datum, negative signed mode `-7`, legal pole `h = 1`. -/
theorem pole_negative_mode
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (t : ℝ) :
    KWCPhys363.radialDeriv v (-7) t 1 =
      deriv (fun u : ℝ => KWCPhys363.prof v (-7) u poleHeight) t :=
  ((radialDeriv_dictionary v hv (-7) t poleHeight).deriv).symm

/-- Local zero-field witness (the SliceCore premise is jointly satisfiable). -/
theorem sliceCore_zero : KWA3SliceCore.SliceCore 0 := by
  have h0 : KWA3SliceCore.sliceValue (0 : KWA3StaticSlices.SliceCorrection) = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; exact contDiff_const
  · rw [h0]; exact HasCompactSupport.zero
  · rw [h0]; intro z hz; simp [tsupport] at hz

/-- Zero twin: both declarations instantiate on the zero original datum. -/
theorem zero_twin (n : ℤ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => KWCPhys363.prof 0 n u poleHeight)
      (KWCPhys363.radialDeriv 0 n t 1) t :=
  radialDeriv_dictionary 0 sliceCore_zero n t poleHeight

end RDEApplication093

import CPhysCartesianFourierAverage066
import CPhysFourierAllAngleReconstruction069
import CPhysFourierEquatorialCollar053

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Matrix

namespace CPhysOriginalFourierDomain069

/-- The literal normalized vector Fourier average, on all Cartesian points. -/
noncomputable def average
    (v : KWA3StaticSlices.SliceCorrection) (n : ℤ) (t : ℝ) :
    KWCPhys363.Cartesian → KWCPhys363.C24 :=
  fun z =>
    (((Real.exp (t / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        (fun k => KWCPhys363.phase (-n) α *
          KWCPhys363.mv (KWCPhys363.Uinv α)
            (fun i : Fin 24 =>
              (KWCPhys363.sourceValue v
                ((Real.exp t) •
                  ![Real.cos α * z 0 - Real.sin α * z 1,
                    Real.sin α * z 0 + Real.cos α * z 1,
                    z 2]) i : ℂ)) k)))

theorem original_fourier_profile_mem_Dn
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ) :
    KWCPhys363.Dn n (KWCPhys363.prof v n t) := by
  change (∃ F : KWCPhys363.Cartesian → KWCPhys363.C24,
    ContDiffOn ℝ (⊤ : ℕ∞) F KWCPhys363.positiveHeight ∧
      ∀ h : KWCPhys363.Height, ∀ φ : ℝ,
        F (KWCPhys363.spherePoint h φ) =
          KWCPhys363.reconstruction n (KWCPhys363.prof v n t) h φ) ∧ _
  refine ⟨⟨average v n t, ?_, ?_⟩, ?_⟩
  · exact (CPhysCartesianFourierAverage066.fourier_average_contDiff v hv n t).contDiffOn
  · intro h φ
    exact CPhysFourierAllAngleReconstruction069.fourier_average_reconstruction v hv n t h φ
  · obtain ⟨ε, hε, hcollar⟩ :=
      CPhysFourierEquatorialCollar053.prof_equatorial_collar v hv t
    exact ⟨ε, hε, fun h hh => hcollar n h hh⟩

end CPhysOriginalFourierDomain069

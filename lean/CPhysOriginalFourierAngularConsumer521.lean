import CPhysOriginalFourierAngularDerivative098

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Matrix

namespace CPhysOriginalFourierAngularConsumer521

theorem full_original_telescope
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (h : KWCPhys363.Height) :
    let F : KWCPhys363.Cartesian → KWCPhys363.C24 := fun z =>
      (((Real.exp (t / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
        (∫ alpha in (0 : ℝ)..(2 * Real.pi),
          (fun k : Fin 24 =>
            KWCPhys363.phase (-n) alpha *
              KWCPhys363.mv (KWCPhys363.Uinv alpha)
                (fun i : Fin 24 =>
                  (KWCPhys363.sourceValue v
                    ((Real.exp t) •
                      ![Real.cos alpha * z 0 - Real.sin alpha * z 1,
                        Real.sin alpha * z 0 + Real.cos alpha * z 1,
                        z 2]) i : ℂ)) k)))
    KWCPhys363.angular n (KWCPhys363.prof v n t) (h : ℝ) =
      fderiv ℝ F (KWCPhys363.spherePoint h 0)
        ![0, KWCPhys363.s (h : ℝ), 0] :=
  CPhysOriginalFourierAngularDerivative098.original_angular_eq_cartesian v hv n t h

theorem spherePoint_hasDerivAt_zero (h : KWCPhys363.Height) :
    HasDerivAt (KWCPhys363.spherePoint h)
      ![0, KWCPhys363.s (h : ℝ), 0] 0 :=
  CPhysOriginalFourierAngularDerivative098.spherePoint_hasDerivAt_zero h

theorem zero_core : KWA3SliceCore.SliceCore (0 : KWA3StaticSlices.SliceCorrection) := by
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun _ : KWCPhys363.Cartesian => (0, 0))
    exact contDiff_const
  · simp [KWA3SliceCore.sliceValue, HasCompactSupport, tsupport, Function.support]
  · simp [KWA3SliceCore.sliceValue, tsupport, Function.support]

theorem zero_half_application :
    let F : KWCPhys363.Cartesian → KWCPhys363.C24 := fun z =>
      (((Real.exp ((0 : ℝ) / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
        (∫ alpha in (0 : ℝ)..(2 * Real.pi),
          (fun k : Fin 24 =>
            KWCPhys363.phase (-(-2 : ℤ)) alpha *
              KWCPhys363.mv (KWCPhys363.Uinv alpha)
                (fun i : Fin 24 =>
                  (KWCPhys363.sourceValue 0
                    ((Real.exp (0 : ℝ)) •
                      ![Real.cos alpha * z 0 - Real.sin alpha * z 1,
                        Real.sin alpha * z 0 + Real.cos alpha * z 1,
                        z 2]) i : ℂ)) k)))
    KWCPhys363.angular (-2) (KWCPhys363.prof 0 (-2) 0) (1 / 2 : ℝ) =
      fderiv ℝ F (KWCPhys363.spherePoint ⟨1 / 2, by norm_num⟩ 0)
        ![0, KWCPhys363.s (1 / 2 : ℝ), 0] :=
  full_original_telescope 0 zero_core (-2) 0 ⟨1 / 2, by norm_num⟩

end CPhysOriginalFourierAngularConsumer521

import CPhysReconstructionAzimuthDerivative098
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false
namespace CPhysDomainAngularCartesian123

theorem spherePoint_hasDerivAt_zero (h : KWCPhys363.Height) :
    HasDerivAt (KWCPhys363.spherePoint h)
      ![0, KWCPhys363.s (h : ℝ), 0] 0 := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [KWCPhys363.spherePoint] using
      (Real.hasDerivAt_cos (0 : ℝ)).const_mul (Real.sqrt (1 - (h : ℝ)^2))
  · simpa [KWCPhys363.spherePoint, KWCPhys363.s, KWCPhys363.p] using
      (Real.hasDerivAt_sin (0 : ℝ)).const_mul (Real.sqrt (1 - (h : ℝ)^2))
  · simpa [KWCPhys363.spherePoint] using
      (hasDerivAt_const (0 : ℝ) (h : ℝ))

theorem positiveHeight_isOpen : IsOpen KWCPhys363.positiveHeight :=
  isOpen_lt continuous_const (continuous_apply 2)

theorem spherePoint_mem_positiveHeight (h : KWCPhys363.Height) (φ : ℝ) :
    KWCPhys363.spherePoint h φ ∈ KWCPhys363.positiveHeight := by
  simpa [KWCPhys363.spherePoint, KWCPhys363.positiveHeight] using h.property.1

theorem domain_angular_eq_cartesian
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    ∃ F : KWCPhys363.Cartesian → KWCPhys363.C24,
      ContDiffOn ℝ (⊤ : ℕ∞) F KWCPhys363.positiveHeight ∧
      ∀ h : KWCPhys363.Height,
        KWCPhys363.angular n g (h : ℝ) =
          fderiv ℝ F (KWCPhys363.spherePoint h 0)
            ![0, KWCPhys363.s (h : ℝ), 0] := by
  obtain ⟨F, hF, hFg⟩ := hg.1
  refine ⟨F, hF, fun h => ?_⟩
  have hd : HasFDerivAt F (fderiv ℝ F (KWCPhys363.spherePoint h 0))
      (KWCPhys363.spherePoint h 0) :=
    ((hF.differentiableOn (by simp)).differentiableAt
      (positiveHeight_isOpen.mem_nhds (spherePoint_mem_positiveHeight h 0))).hasFDerivAt
  have hc : HasDerivAt (fun φ => F (KWCPhys363.spherePoint h φ))
      (fderiv ℝ F (KWCPhys363.spherePoint h 0)
        ![0, KWCPhys363.s (h : ℝ), 0]) 0 :=
    hd.comp_hasDerivAt (0 : ℝ) (spherePoint_hasDerivAt_zero h)
  have heq : (fun φ => F (KWCPhys363.spherePoint h φ)) =
      KWCPhys363.reconstruction n g h := by
    funext φ
    exact hFg h φ
  rw [heq] at hc
  exact (CPhysReconstructionAzimuthDerivative098.reconstruction_hasDerivAt_zero
    n g h).unique hc
end CPhysDomainAngularCartesian123

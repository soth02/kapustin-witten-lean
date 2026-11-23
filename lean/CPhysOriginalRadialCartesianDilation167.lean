import CPhysOriginalFourierDomain069

set_option autoImplicit false

namespace CPhysOriginalRadialCartesianDilation167

/-- The literal rotation used inside `CPhysOriginalFourierDomain069.average`
commutes with every real dilation of the Cartesian input. -/
theorem rotation_smul (α a : ℝ) (z : KWCPhys363.Cartesian) :
    (![Real.cos α * (a • z) 0 - Real.sin α * (a • z) 1,
        Real.sin α * (a • z) 0 + Real.cos α * (a • z) 1,
        (a • z) 2] : KWCPhys363.Cartesian) =
      a • (![Real.cos α * z 0 - Real.sin α * z 1,
        Real.sin α * z 0 + Real.cos α * z 1,
        z 2] : KWCPhys363.Cartesian) := by
  funext i
  fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

/-- Real scalar action on the public `C24` Pi space agrees with the action of
the complex-coerced scalar, factored through the original normalization. -/
theorem real_smul_ofReal_smul (r c : ℝ) (x : KWCPhys363.C24) :
    (((r * c : ℝ) : ℂ) • x) = r • (((c : ℝ) : ℂ) • x) := by
  rw [← Complex.coe_smul, smul_smul, Complex.ofReal_mul]

/-- All-Cartesian dilation identity for the literal normalized original
Fourier average (no SliceCore, integrability, domain or differentiability
guard). -/
theorem original_average_dilation
    (v : KWA3StaticSlices.SliceCorrection) (n : ℤ) (u : ℝ)
    (z : KWCPhys363.Cartesian) :
    CPhysOriginalFourierDomain069.average v n u z =
      Real.exp (u / 2) •
        CPhysOriginalFourierDomain069.average v n 0 (Real.exp u • z) := by
  unfold CPhysOriginalFourierDomain069.average
  simp only [zero_div, Real.exp_zero, one_mul, one_smul, rotation_smul]
  exact real_smul_ofReal_smul _ _ _

end CPhysOriginalRadialCartesianDilation167

import Input3ModeJump
import Input3VerticalODE

open MeasureTheory Set
open GmOffDiagSym159 Input3SeparatedKernel
noncomputable section

namespace Input3ModeJump

/-- The distributional height derivative of each entry of the actual joined Fourier mode. -/
theorem weak_mode (n : Lattice) {a s b : ℝ} (ha : 0 < a) (has : a < s)
    (hsb : s < b) (k l : Fin 24)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ) (hφa : φ a = 0) (hφb : φ b = 0) :
    -(∫ y in a..b, coeff 0 y s n k l * deriv φ y) =
      (∫ y in a..b, ((y⁻¹ : ℝ) : ℂ) * coeff 4 y s n k l * φ y) +
        (1 : M24) k l * φ s :=
  weak_mode_of_deriv n ha has hsb k l
    (fun _ hy => Input3VerticalODE.kMinus_deriv n hy s k l)
    (fun _ hy => Input3VerticalODE.kPlus_deriv n hy s k l) φ hφ hφa hφb

/-- Multiplying the distributional derivative by height gives source weight s at y=s. -/
theorem weak_weighted_mode (n : Lattice) {a s b : ℝ} (ha : 0 < a) (has : a < s)
    (hsb : s < b) (k l : Fin 24)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ) (hφa : φ a = 0) (hφb : φ b = 0) :
    -(∫ y in a..b, coeff 0 y s n k l * (φ y + (y : ℂ) * deriv φ y)) =
      (∫ y in a..b, coeff 4 y s n k l * φ y) + (1 : M24) k l * ((s : ℂ) * φ s) := by
  let ψ (y : ℝ) : ℂ := (y : ℂ) * φ y
  have hψ : ContDiff ℝ 1 ψ := Complex.ofRealCLM.contDiff.mul hφ
  have hd (y : ℝ) : deriv ψ y = φ y + (y : ℂ) * deriv φ y := by
    simpa [ψ] using (((hasDerivAt_id y).ofReal_comp).mul
      ((hφ.differentiable (by norm_num) y).hasDerivAt)).deriv
  have h := weak_mode n ha has hsb k l ψ hψ (by simp [ψ, hφa]) (by simp [ψ, hφb])
  simp_rw [hd] at h
  convert h using 2
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (has.trans hsb).le] at hy
  have hyn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (ha.trans_le hy.1))
  dsimp [ψ]
  rw [Complex.ofReal_inv]
  field_simp
  ring

end Input3ModeJump

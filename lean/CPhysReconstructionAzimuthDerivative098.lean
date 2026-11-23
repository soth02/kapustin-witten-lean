import CPhysData
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi

set_option autoImplicit false

namespace CPhysReconstructionAzimuthDerivative098

section MatrixEntries
attribute [local instance] Matrix.linftyOpSemiNormedRing
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The matrix norm is local to the proof; this statement has only scalar norms. -/
theorem U_entry_hasDerivAt_zero (i j : Fin 24) :
    HasDerivAt (fun phi : ℝ => KWCPhys363.U phi i j)
      (KWCPhys363.G i j) 0 := by
  let ev : KWCPhys363.Mat24 →L[ℝ] ℝ :=
    { toLinearMap :=
        (LinearMap.proj j : (Fin 24 → ℝ) →ₗ[ℝ] ℝ).comp
          (LinearMap.proj i : KWCPhys363.Mat24 →ₗ[ℝ] (Fin 24 → ℝ))
      cont := continuous_apply_apply i j }
  have hd : HasDerivAt (fun u : ℝ => NormedSpace.exp ℝ (u • KWCPhys363.G))
      (NormedSpace.exp ℝ ((0 : ℝ) • KWCPhys363.G) * KWCPhys363.G) 0 :=
    hasDerivAt_exp_smul_const KWCPhys363.G (0 : ℝ)
  have hc := ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hc
  exact hc
end MatrixEntries

theorem U_zero : KWCPhys363.U 0 = 1 := by
  unfold KWCPhys363.U
  rw [zero_smul, NormedSpace.exp_zero]

theorem phase_hasDerivAt_zero (n : ℤ) :
    HasDerivAt (KWCPhys363.phase n) (Complex.I * (n : ℂ)) 0 := by
  have hl : HasDerivAt (fun φ : ℝ => Complex.I * (n : ℂ) * (φ : ℂ))
      (Complex.I * (n : ℂ) * 1) 0 :=
    (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (Complex.I * (n : ℂ))
  have he := hl.cexp
  unfold KWCPhys363.phase
  simpa using he

theorem phase_zero (n : ℤ) : KWCPhys363.phase n 0 = 1 := by
  simp [KWCPhys363.phase]

theorem reconstruction_hasDerivAt_zero
    (n : ℤ) (g : KWCPhys363.P) (h : KWCPhys363.Height) :
    HasDerivAt (KWCPhys363.reconstruction n g h)
      (KWCPhys363.angular n g (h : ℝ)) 0 := by
  have hext : KWCPhys363.extend g (h : ℝ) = g h := by
    unfold KWCPhys363.extend
    rw [dif_pos h.property]
  rw [hasDerivAt_pi]
  intro i
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin 24)),
      HasDerivAt
        (fun φ : ℝ => ((KWCPhys363.U φ i k : ℝ) : ℂ) *
          (KWCPhys363.phase n φ * g h k))
        (((KWCPhys363.G i k : ℝ) : ℂ) * (KWCPhys363.phase n 0 * g h k) +
          ((KWCPhys363.U 0 i k : ℝ) : ℂ) *
            (Complex.I * (n : ℂ) * g h k)) 0 := by
    intro k _
    exact (U_entry_hasDerivAt_zero i k).ofReal_comp.mul
      ((phase_hasDerivAt_zero n).mul_const (g h k))
  have hs := HasDerivAt.sum hterm
  unfold KWCPhys363.reconstruction KWCPhys363.mv
  convert hs using 1
  have h1 : ∑ k : Fin 24, ((KWCPhys363.U 0 i k : ℝ) : ℂ) *
      (Complex.I * (n : ℂ) * g h k) = Complex.I * (n : ℂ) * g h i := by
    rw [U_zero, Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Matrix.one_apply_ne (Ne.symm hb)]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [Finset.sum_add_distrib, h1, phase_zero]
  simp only [KWCPhys363.angular, KWCPhys363.mv, hext, one_mul]
  ring
end CPhysReconstructionAzimuthDerivative098

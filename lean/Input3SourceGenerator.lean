import Input3FibreODE

open GmOffDiagSym159 Input3SeparatedKernel Input3Clifford Input3FibreODE
set_option autoImplicit false
noncomputable section

namespace Input3SourceHeight

noncomputable def generator (n : Lattice) (s : ℝ) : M24 :=
  ((s⁻¹ : ℝ) : ℂ) • Ac + Hn n

theorem right_eigen (a : ℕ) (ha : a = 1 ∨ a = 2) :
    Ec a * Ac = (a : ℂ) • Ec a ∧ Ec (-(a:ℤ)) * Ac = -(a : ℂ) • Ec (-(a:ℤ)) := by
  have eigen (i : Fin 4) :
      castQ (MWLitModeSpectralResolution856.spectralProjector i) * Ac =
        ((MWLitModeSpectralResolution856.spectralEigenvalue i : ℝ) : ℂ) •
          castQ (MWLitModeSpectralResolution856.spectralProjector i) := by
    change _ * castQ KWXprimeU0.Acoord = _
    rw [← map_mul, (MWLitModeSpectralResolution856.spectral_eigen i).2]
    ext k l
    change ((((MWLitModeSpectralResolution856.spectralEigenvalue i *
      MWLitModeSpectralResolution856.spectralProjector i k l : ℚ) : ℝ) : ℂ)) = _
    push_cast
    rfl
  rcases ha with rfl | rfl
  · constructor
    · have e := eigen 0
      change Ec 1 * Ac = (((1 : ℚ) : ℝ) : ℂ) • Ec 1 at e
      simpa using e
    · have e := eigen 2
      change Ec (-1) * Ac = (((-1 : ℚ) : ℝ) : ℂ) • Ec (-1) at e
      simpa using e
  · constructor
    · have e := eigen 1
      change Ec 2 * Ac = (((2 : ℚ) : ℝ) : ℂ) • Ec 2 at e
      simpa using e
    · have e := eigen 3
      change Ec (-2) * Ac = (((-2 : ℚ) : ℝ) : ℂ) • Ec (-2) at e
      simpa using e

theorem right_block (n : Lattice) (hn : n ≠ 0) (a : ℕ) (ha : a=1 ∨ a=2)
    (s p q r t : ℝ) :
    -(blk n a p q r t * generator n s) =
      blk n a (-(a/s*p + lam n*q)) (a/s*q - lam n*p)
        (-(a/s*r + lam n*t)) (a/s*t - lam n*r) := by
  have h1 := (right_eigen a ha).1
  have h2 := (right_eigen a ha).2
  have h3 : (Ec a * Tn n) * Ac = -(a : ℂ) • (Ec a * Tn n) := by
    rw [← (T_flip n a ha).2, mul_assoc, h2, Matrix.mul_smul]
  have h4 : (Tn n * Ec a) * Ac = (a : ℂ) • (Tn n * Ec a) := by
    rw [mul_assoc, h1, Matrix.mul_smul]
  have ht : Tn n * Hn n = (lam n : ℂ) • (1 : M24) := by
    rw [← H_T n hn]
    simp only [Tn, Matrix.smul_mul, Matrix.mul_smul]
  have g1 : Ec a * Hn n = (lam n : ℂ) • (Ec a * Tn n) := by
    rw [H_as_T n hn, Matrix.mul_smul]
  have g2 : (Ec a * Tn n) * Hn n = (lam n : ℂ) • Ec a := by
    rw [mul_assoc, ht, Matrix.mul_smul, mul_one]
  have g3 : (Tn n * Ec a) * Hn n = (lam n : ℂ) • Ec (-(a:ℤ)) := by
    rw [(T_flip n a ha).1, mul_assoc, ht, Matrix.mul_smul, mul_one]
  have g4 : Ec (-(a:ℤ)) * Hn n = (lam n : ℂ) • (Tn n * Ec a) := by
    rw [H_as_T n hn, Matrix.mul_smul, (T_flip n a ha).1]
  simp only [generator, blk, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
    h1, h2, h3, h4, g1, g2, g3, g4]
  push_cast
  match_scalars <;> ring

end Input3SourceHeight

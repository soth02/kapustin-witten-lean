import Input3FiniteClifford

open GmOffDiagSym159 Input3SeparatedKernel
set_option autoImplicit false
noncomputable section
namespace Input3Clifford

/-- Commuting past the even factor and flipping the odd factor exchanges both
spectral projectors. -/
theorem flip_Q (j : Fin 3) (a : ℕ) (ha : a = 1 ∨ a = 2) :
    signedJ j * MWLitFibreSpectralProjectors149.P149 a =
      MWLitFibreSpectralProjectors149.P149 (-(a:ℤ)) * signedJ j ∧
    signedJ j * MWLitFibreSpectralProjectors149.P149 (-(a:ℤ)) =
      MWLitFibreSpectralProjectors149.P149 a * signedJ j := by
  let J := signedJ j
  let A := KWXprimeU0.Alit
  have h : J * A = -(A * J) := anticomm_Q j
  have h2 : J * KWXprimeU0.A2lit = KWXprimeU0.A2lit * J := by
    rw [← KWXprimeU0.Alit_sq]
    change J * (A*A) = (A*A)*J
    rw [← mul_assoc, h, neg_mul, mul_assoc, h, mul_neg, neg_neg, ← mul_assoc]
  have f1 : J * (4 - KWXprimeU0.A2lit) = (4 - KWXprimeU0.A2lit) * J := by
    rw [mul_sub, sub_mul, h2]; noncomm_ring
  have f2 : J * (KWXprimeU0.A2lit - 1) = (KWXprimeU0.A2lit - 1) * J := by
    rw [mul_sub, sub_mul, h2]; noncomm_ring
  have s1 : J * (1+A) = (1-A)*J := by rw [mul_add, sub_mul, h]; noncomm_ring
  have s2 : J * (1-A) = (1+A)*J := by rw [mul_sub, add_mul, h]; noncomm_ring
  have s3 : J * (2+A) = (2-A)*J := by rw [mul_add, sub_mul, h]; noncomm_ring
  have s4 : J * (2-A) = (2+A)*J := by rw [mul_sub, add_mul, h]; noncomm_ring
  change J * _ = _ * J ∧ J * _ = _ * J
  rcases ha with rfl | rfl
  · change J * MWLitSpModeContract784.E1coord = MWLitSpModeContract784.Em1coord * J ∧
      J * MWLitSpModeContract784.Em1coord = MWLitSpModeContract784.E1coord * J
    unfold MWLitSpModeContract784.E1coord MWLitSpModeContract784.Em1coord
    constructor <;> rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc J, f1, mul_assoc _ J]
    · rw [s1, ← mul_assoc]
    · rw [s2, ← mul_assoc]
  · change J * MWLitSpModeContract784.E2coord = MWLitSpModeContract784.Em2coord * J ∧
      J * MWLitSpModeContract784.Em2coord = MWLitSpModeContract784.E2coord * J
    unfold MWLitSpModeContract784.E2coord MWLitSpModeContract784.Em2coord
    constructor <;> rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc J, f2, mul_assoc _ J]
    · rw [s3, ← mul_assoc]
    · rw [s4, ← mul_assoc]

noncomputable def castQ : QMat →+* M24 :=
  (Complex.ofRealHom.comp (Rat.castHom ℝ)).mapMatrix

theorem Jcast (j : Fin 3) : Jc j = castQ (signedJ j) := by
  rw [← signedJ_eq]; rfl

theorem J_square (i : Fin 3) : Jc i * Jc i = -1 := by
  rw [Jcast, ← map_mul, square_Q, map_neg, map_one]

theorem J_cross (i j : Fin 3) (h : i ≠ j) : Jc i * Jc j = -(Jc j * Jc i) := by
  rw [Jcast, Jcast, ← map_mul, cross_Q i j h, map_neg, map_mul]

theorem J_flip (j : Fin 3) (a : ℕ) (ha : a = 1 ∨ a = 2) :
    Jc j * Ec a = Ec (-(a:ℤ)) * Jc j ∧ Jc j * Ec (-(a:ℤ)) = Ec a * Jc j := by
  rw [Jcast]
  constructor
  · simpa only [map_mul] using congrArg castQ (flip_Q j a ha).1
  · simpa only [map_mul] using congrArg castQ (flip_Q j a ha).2

theorem A_eigen (a : ℕ) (ha : a = 1 ∨ a = 2) :
    Ac * Ec a = (a : ℂ) • Ec a ∧ Ac * Ec (-(a:ℤ)) = -(a : ℂ) • Ec (-(a:ℤ)) := by
  have eigen (i : Fin 4) :
      Ac * castQ (MWLitModeSpectralResolution856.spectralProjector i) =
        ((MWLitModeSpectralResolution856.spectralEigenvalue i : ℝ) : ℂ) •
          castQ (MWLitModeSpectralResolution856.spectralProjector i) := by
    change castQ KWXprimeU0.Acoord * _ = _
    rw [← map_mul, (MWLitModeSpectralResolution856.spectral_eigen i).1]
    ext k l
    change ((((MWLitModeSpectralResolution856.spectralEigenvalue i *
      MWLitModeSpectralResolution856.spectralProjector i k l : ℚ) : ℝ) : ℂ)) = _
    push_cast; rfl
  rcases ha with rfl | rfl
  · constructor
    · have e := eigen 0
      change Ac * Ec 1 = (((1 : ℚ) : ℝ) : ℂ) • Ec 1 at e
      simpa using e
    · have e := eigen 2
      change Ac * Ec (-1) = (((-1 : ℚ) : ℝ) : ℂ) • Ec (-1) at e
      simpa using e
  · constructor
    · have e := eigen 1
      change Ac * Ec 2 = (((2 : ℚ) : ℝ) : ℂ) • Ec 2 at e
      simpa using e
    · have e := eigen 3
      change Ac * Ec (-2) = (((-2 : ℚ) : ℝ) : ℂ) • Ec (-2) at e
      simpa using e

end Input3Clifford

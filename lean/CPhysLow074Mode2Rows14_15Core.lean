import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
set_option autoImplicit false
open KWCPhys363
open CPhysOutputHermitianSymmetries134
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows14_15Clearing240
theorem ofRealHom_apply (x : ℝ) : Complex.ofRealHom x = (x : ℂ) := rfl
noncomputable def Fn (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (Complex.I * (2 : ℂ)) • 1 + lift (G + a h • L)
noncomputable def Mn : Matrix (Fin 24) (Fin 24) ℂ := (2 : ℂ) • 1 - Complex.I • lift G
noncomputable def E (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) • ((Fn h).conjTranspose * Fn h) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 + (2 : ℂ) • Mn -
  ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn)
noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT
noncomputable def C4 : Mat24 := (Tx + Tt) + (Tx + Tt) * (Tx + Tt)
noncomputable def C2 : Mat24 := (4 : ℝ) • Tx + (4 : ℝ) • ((Tx + Tt) * Tt + Tt * (Tx + Tt))
noncomputable def C1 : Mat24 := (-(16 / 3 : ℝ)) • (Y * L) +
  (8 / 3 : ℝ) • (X * Tx) - (16 / 3 : ℝ) • (X * Tt) +
  (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))
noncomputable def C0 : Mat24 := (16 / 3 : ℝ) • Tt -
  (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)
theorem N_form (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • C4 + (r ^ 2 * h ^ 2) • C2 + (r * h ^ 3) • C1 + h ^ 4 • C0 :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r
noncomputable def Areal (h : ℝ) : Mat24 :=
  (4 * (p h)⁻¹ + 1 / (4 * h ^ 2) + 4 - 4 * (h ^ 2 / p h)) • 1 -
  (p h)⁻¹ • ((G + a h • L) * (G + a h • L)) +
  (h ^ 2 * (q h) ^ 2)⁻¹ • ZPN209.litN h (s h) +
  (h ^ 2 / p h) • (G * G)
noncomputable def Bimag (h : ℝ) : Mat24 :=
  (-4 * (p h)⁻¹) • (G + a h • L) - (2 : ℝ) • G +
  (4 * (h ^ 2 / p h)) • G
end CPhysLow074Mode2Rows14_15Clearing240

import CPhysLow074PhysicalResidual238Rows
import CPhysLow074Mode2Rows00_01Clearing240
import CPhysLow074Mode2Rows02_03Clearing240
import CPhysLow074Mode2Rows04_05Clearing240
import CPhysLow074Mode2Rows06_07Clearing240
import CPhysLow074Mode2Rows08_09Clearing240
import CPhysLow074Mode2Rows10_11Clearing240
import CPhysLow074Mode2Rows12_13Clearing240
import CPhysLow074Mode2Rows14_15Clearing240
import CPhysLow074Mode2Rows16_17Clearing240
import CPhysLow074Mode2Rows18_19Clearing240
import CPhysLow074Mode2Rows20_21Clearing240
import CPhysLow074Mode2Rows22_23Clearing240
import CPhysLow074Mode3Rows00_01Clearing240
import CPhysLow074Mode3Rows02_03Clearing240
import CPhysLow074Mode3Rows04_05Clearing240
import CPhysLow074Mode3Rows06_07Clearing240
import CPhysLow074Mode3Rows08_09Clearing240
import CPhysLow074Mode3Rows10_11Clearing240
import CPhysLow074Mode3Rows12_13Clearing240
import CPhysLow074Mode3Rows14_15Clearing240
import CPhysLow074Mode3Rows16_17Clearing240
import CPhysLow074Mode3Rows18_19Clearing240
import CPhysLow074Mode3Rows20_21Clearing240
import CPhysLow074Mode3Rows22_23Clearing240
import CPhysLow074FullPolynomialPSD238
import CPhysLiteralSignedPotentialQuadratic223
import CPhysRealification140
import CPhysRiccatiMassBound162
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074PhysicalResidual238
theorem literal_low074_physical_residual_ge_one
    (m : ℤ) (hm : m = 2 ∨ m = 3) :
    let B : ℝ → Mat24 := fun u => (M u).transpose * C u;
    let R : ℝ → Mat24 := fun u => B u * (G + a u • L) +
      (M u).transpose * V0 u - (1 / 2 : ℝ) • (1 : Mat24);
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u i j =>
      (R u i j : ℂ) + Complex.I * (m : ℂ) * (B u i j : ℂ);
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ);
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
      fun u => (s u : ℂ) • (Xc * Z u);
    let Kp : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
      fun u i j => deriv (fun v : ℝ => K v i j) u;
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
      (m : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • Gc;
    let Residual : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u =>
      (Z u).conjTranspose * Z u - Kp u +
        ((1 / (4 * u ^ 2) + 3 / 4 : ℝ) : ℂ) • 1 +
        (2 : ℂ) • Mn - ((u ^ 2 / p u : ℝ) : ℂ) • (Mn * Mn);
    ∀ u : ℝ, 0 < u → u < 1 → ∀ x : C24,
      square x ≤ (∑ i : Fin 24, ∑ j : Fin 24,
        star (x i) * Residual u i j * x j).re := by
  intro B R Z Xc K Kp Gc Mn Residual u hu0 hu1 x
  change square x ≤ (CPhysLiteralSignedPotentialQuadratic223.pair x
    (CPhysLow074PhysicalResidual238.residual m u)).re
  have hn := CPhysLow074PhysicalResidual238.E_nonneg m hm u hu0 hu1 x
  have he := CPhysLow074PhysicalResidual238.residual_pairing m u hu0 hu1 x
  linarith

end CPhysLow074PhysicalResidual238

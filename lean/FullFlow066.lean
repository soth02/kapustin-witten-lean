/-
Packet 066 -- lane A: the ARBITRARY-angle flow equation for the frozen pole rotation.

Packet 065 proved the flow equation only at `φ = 0` (`hasDerivAt_Ucoord065`).  This file
upgrades it to every angle: `d/dθ U065 θ x = J065 (U065 φ x)` at `θ = φ`, with the frozen
generator applied to the frozen rotation on the right-hand side and no extra hypothesis.

No definition of the frozen data modules is redefined here.
-/
import RotationFlow065
import GeneratorKernel065
import ComplexPoleData066
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false
set_option maxRecDepth 8000

namespace KWPole066

open KWPole065

/-! ### 1. The algebraic identity `J (U φ x) = cos φ · J x + sin φ · J² x`.

This is the finite-rotation form of `J³ = -J`; it is checked here row by row on the 24
literal slots of the frozen sparse generator. -/

theorem J065_U065_apply066 (φ : ℝ) (x : Fin 24 → ℝ) (i : Fin 24) :
    J065 (U065 φ x) i = Real.cos φ * J065 x i + Real.sin φ * J065 (J065 x) i := by
  fin_cases i <;>
    simp only [U065, J065, valF24_065_0, valF24_065_1, valF24_065_2, valF24_065_3,
      valF24_065_4, valF24_065_5, valF24_065_6, valF24_065_7, valF24_065_8, valF24_065_9,
      valF24_065_10, valF24_065_11, valF24_065_12, valF24_065_13, valF24_065_14,
      valF24_065_15, valF24_065_16, valF24_065_17, valF24_065_18, valF24_065_19,
      valF24_065_20, valF24_065_21, valF24_065_22, valF24_065_23] <;>
    ring

/-! ### 2. The flow equation at an arbitrary angle. -/

theorem hasDerivAt_U065_all066 (φ : ℝ) (x : Fin 24 → ℝ) (i : Fin 24) :
    HasDerivAt (fun θ => U065 θ x i) (J065 (U065 φ x) i) φ := by
  have h1 : HasDerivAt (fun θ : ℝ => Real.sin θ * J065 x i) (Real.cos φ * J065 x i) φ :=
    (Real.hasDerivAt_sin φ).mul_const (J065 x i)
  have hc : HasDerivAt (fun θ : ℝ => 1 - Real.cos θ) (Real.sin φ) φ := by
    simpa using (Real.hasDerivAt_cos φ).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun θ : ℝ => (1 - Real.cos θ) * J065 (J065 x) i)
      (Real.sin φ * J065 (J065 x) i) φ := hc.mul_const (J065 (J065 x) i)
  have h3 := ((hasDerivAt_const φ (x i)).add h1).add h2
  rw [J065_U065_apply066]
  simpa [U065] using h3

/-! ### 3. The same flow equation for the complexified rotation.

`Uc066` is the complexification of the frozen finite rotation and `Jc066` is the frozen
literal generator bundled as a real continuous-linear operator; the derivative below is
VECTOR-valued in `Fin 24 -> C`. -/

theorem hasDerivAt_Uc066_coord066 (φ : ℝ) (z : Fin 24 → ℂ) (i : Fin 24) :
    HasDerivAt (fun θ => Uc066 θ z i) (Jc066 (Uc066 φ z) i) φ := by
  have hre := hasDerivAt_U065_all066 φ (re066 z) i
  have him := hasDerivAt_U065_all066 φ (im066 z) i
  have h := (hre.ofReal_comp).add ((him.ofReal_comp).const_mul Complex.I)
  have hgoal : Jc066 (Uc066 φ z) i
      = ((J065 (U065 φ (re066 z)) i : ℝ) : ℂ)
        + Complex.I * ((J065 (U065 φ (im066 z)) i : ℝ) : ℂ) := by
    rw [Jc066_apply066, Uc066_re066, Uc066_im066]
    rfl
  rw [hgoal]
  exact h

theorem hasDerivAt_Uc066 (φ : ℝ) (z : Fin 24 → ℂ) :
    HasDerivAt (fun θ => Uc066 θ z) (Jc066 (Uc066 φ z)) φ :=
  hasDerivAt_pi.2 fun i => hasDerivAt_Uc066_coord066 φ z i

theorem Uc066_zero (z : Fin 24 → ℂ) : Uc066 0 z = z := Uc066_zero066 z

end KWPole066

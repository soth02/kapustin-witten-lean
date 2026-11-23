/-
Packet 066 -- FROZEN DATA MODULE for the smooth complex pole-profile bridge.

This module introduces DATA and its small evaluation API only.  It proves no flow equation,
no exponential equality and no boundary limit; those are `FullFlow066`, `ComplexRotation066`,
`ExpComparison066`, `LocalD1Chart066` and `D1Boundary066`.

  * `re066`, `im066`, `complexify066`, `realify066` are the real/complex identification.
    `realify066` lands in the accepted `cat055` convention (real 24 coordinates first).
  * `Jc066` is the SAME literal sparse table as the accepted `KWPole065.J065`, bundled as a
    real continuous-linear operator on `Fin 24 -> C` through `ContinuousLinearMap.pi` /
    `ContinuousLinearMap.proj`.  `Jc066_apply066` proves it is the real presentation
    `z |-> complexify066 (J065 (re066 z)) (J065 (im066 z))` demanded by the plan, and
    `Jc066_smul_complex066` records that it is in fact complex-linear.
  * `Uc066` is the complexification of the accepted FINITE rotation `U065`.  It is NOT asserted
    here to equal a `NormedSpace.exp` value; that is `ExpComparison066`.
  * `ExpU066` is the actual real-scalar Banach-algebra power-series exponential of the literal
    bundled operator, not a definition by the finite formula.
  * `Xi066 phi z = (ExpU066 phi z) * e^{i phi}` is the positive-winding pole reconstruction.
  * `D1Spec066` is the written 052 smooth complex profile domain with an explicit local radius.

Sign and winding conventions are frozen here and are never switched later in the packet.
-/
import RotationFlow065
import CompactData061
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option autoImplicit false

namespace KWPole066

open KWDensity055 KWPole065

/-! ### 1. The real/complex identification. -/

noncomputable def re066 (z : Fin 24 → ℂ) : Fin 24 → ℝ := fun i => (z i).re

noncomputable def im066 (z : Fin 24 → ℂ) : Fin 24 → ℝ := fun i => (z i).im

noncomputable def complexify066 (u v : Fin 24 → ℝ) : Fin 24 → ℂ :=
  fun i => (u i : ℂ) + Complex.I * (v i : ℂ)

noncomputable def realify066 (z : Fin 24 → ℂ) : Fin 48 → ℝ := cat055 (re066 z) (im066 z)

theorem complex_split066 (w : ℂ) : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by
  rw [mul_comm]; exact Complex.re_add_im w

theorem re066_complexify066 (u v : Fin 24 → ℝ) : re066 (complexify066 u v) = u := by
  funext i; simp [re066, complexify066]

theorem im066_complexify066 (u v : Fin 24 → ℝ) : im066 (complexify066 u v) = v := by
  funext i; simp [im066, complexify066]

theorem complexify066_re_im066 (z : Fin 24 → ℂ) : complexify066 (re066 z) (im066 z) = z := by
  funext i; simpa [complexify066, re066, im066] using complex_split066 (z i)

theorem realify066_eq066 (z : Fin 24 → ℂ) :
    realify066 z = cat055 (fun i => (z i).re) (fun i => (z i).im) := rfl

/-! ### 2. The literal sparse generator, bundled as a real continuous-linear operator. -/

/-- The column read by row `a` of the literal table of `KWPole065.J065` (rows that are zero read
column `0`, which the sign below annihilates). -/
noncomputable def jcIdx066 (a : Fin 24) : Fin 24 :=
  match (a : ℕ) with
  | 0 => 21
  | 1 => 22
  | 2 => 23
  | 9 => 12
  | 10 => 13
  | 11 => 14
  | 12 => 9
  | 13 => 10
  | 14 => 11
  | 21 => 0
  | 22 => 1
  | 23 => 2
  | _ => 0

/-- The sign of row `a` of the literal table of `KWPole065.J065`; `0` on the zero rows. -/
noncomputable def jcSign066 (a : Fin 24) : ℝ :=
  match (a : ℕ) with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 9 => -1
  | 10 => -1
  | 11 => -1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 21 => -1
  | 22 => -1
  | 23 => -1
  | _ => 0

/-- The FIXED real continuous-linear generator on the 24 complex slots.  Row `a` is
`jcSign066 a` times the coordinate projection onto slot `jcIdx066 a`; this is the same literal
sparse table as the accepted `KWPole065.J065`, and `Jc066_apply066` proves it. -/
noncomputable def Jc066 : (Fin 24 → ℂ) →L[ℝ] (Fin 24 → ℂ) :=
  ContinuousLinearMap.pi (fun a => jcSign066 a • ContinuousLinearMap.proj (R := ℝ) (jcIdx066 a))

theorem Jc066_row066 (z : Fin 24 → ℂ) (a : Fin 24) :
    Jc066 z a = jcSign066 a • z (jcIdx066 a) := rfl

theorem Jc066_apply066 (z : Fin 24 → ℂ) :
    Jc066 z = complexify066 (J065 (re066 z)) (J065 (im066 z)) := by
  funext a
  rw [Jc066_row066]
  fin_cases a <;>
    simp [jcSign066, jcIdx066, complexify066, re066, im066, J065] <;>
    (apply Complex.ext <;> simp)

theorem Jc066_re066 (z : Fin 24 → ℂ) : re066 (Jc066 z) = J065 (re066 z) := by
  rw [Jc066_apply066, re066_complexify066]

theorem Jc066_im066 (z : Fin 24 → ℂ) : im066 (Jc066 z) = J065 (im066 z) := by
  rw [Jc066_apply066, im066_complexify066]

/-- The real bundle is in fact the real presentation of a COMPLEX-linear operator. -/
theorem Jc066_smul_complex066 (c : ℂ) (z : Fin 24 → ℂ) : Jc066 (c • z) = c • Jc066 z := by
  funext a
  have h1 : Jc066 (c • z) a = jcSign066 a • (c • z (jcIdx066 a)) := Jc066_row066 _ _
  have h2 : (c • Jc066 z) a = c • (jcSign066 a • z (jcIdx066 a)) := by
    rw [Pi.smul_apply, Jc066_row066]
  rw [h1, h2, smul_comm]

/-! ### 3. The complexified finite rotation, the actual exponential, and the phase. -/

noncomputable def Uc066 (φ : ℝ) (z : Fin 24 → ℂ) : Fin 24 → ℂ :=
  complexify066 (U065 φ (re066 z)) (U065 φ (im066 z))

/-- The ACTUAL real-scalar Banach-algebra power-series exponential of `φ • Jc066`. -/
noncomputable def ExpU066 (φ : ℝ) (z : Fin 24 → ℂ) : Fin 24 → ℂ :=
  (NormedSpace.exp ℝ (φ • Jc066)) z

noncomputable def Phase066 (φ : ℝ) : ℂ := Complex.exp ((φ : ℂ) * Complex.I)

noncomputable def Xi066 (φ : ℝ) (z : Fin 24 → ℂ) : Fin 24 → ℂ :=
  fun i => ExpU066 φ z i * Phase066 φ

theorem Uc066_re066 (φ : ℝ) (z : Fin 24 → ℂ) : re066 (Uc066 φ z) = U065 φ (re066 z) :=
  re066_complexify066 _ _

theorem Uc066_im066 (φ : ℝ) (z : Fin 24 → ℂ) : im066 (Uc066 φ z) = U065 φ (im066 z) :=
  im066_complexify066 _ _

theorem Uc066_zero066 (z : Fin 24 → ℂ) : Uc066 0 z = z := by
  rw [Uc066, U065_zero065, U065_zero065, complexify066_re_im066]

theorem Phase066_eq066 (φ : ℝ) : Phase066 φ = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
  rw [Phase066, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-! ### 4. The frozen smooth complex profile domain `D1`. -/

/-- The written 052 smooth pole domain, with an explicit local radius `ε` instead of a germ.
Clause 1 is interior smoothness, clause 2 is the profile's OWN equatorial collar, clause 3 is
the smooth Cartesian reconstruction near the pole along every ray.  No endpoint limit, no
projector condition and no boundary limit is part of this predicate. -/
def D1Spec066 (ζ : ℝ → Fin 24 → ℂ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) ζ (Set.Ioo (0 : ℝ) 1) ∧
  (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ h ∈ Set.Ioo (0 : ℝ) δ, ζ h = 0) ∧
  (∃ (ε : ℝ) (F : ℝ × ℝ → Fin 24 → ℂ), 0 < ε ∧ ContDiffAt ℝ (⊤ : ℕ∞) F (0, 0) ∧
    ∀ h ∈ Set.Ioo (0 : ℝ) 1, KWCompact061.sCurve061 h < ε → ∀ φ : ℝ,
      F (KWCompact061.sCurve061 h * Real.cos φ, KWCompact061.sCurve061 h * Real.sin φ)
        = Xi066 φ (ζ h))

end KWPole066

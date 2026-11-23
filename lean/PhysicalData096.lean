/-
Packet 096 -- the ACTUAL physical mode-two matrix.

Every object below is defined from the frozen accepted packet-055 actions
`KWDensity055.A055`, `D055`, `Cphi055`, `Gamma055` by applying them to the
standard vectors `Pi.single j 1`, exactly as the frozen 096 plan prescribes.
Nothing here is defined from the desired block answer.

  B = Aᵀ D + (1/2) Aᵀ Γᵀ
  H = Dᵀ D + (Γ D + (Γ D)ᵀ)/2
  X = Aᵀ C,  Y = Dᵀ C,  Z = Γ C
  R(h) i j = H(h) i j - deriv (fun t => B t i j) h
  S(h) i j = -deriv (fun t => X t i j) h + Y h i j - Y h j i + Z h i j
  Kphys2(h) = [[R + (4/p + 2) I, -2 S], [2 S, R + (4/p + 2) I]],   p = 1 - h^2

`s` is always `Real.sqrt (1 - h^2)`, so the `deriv` above is a genuine
derivative along the square-root curve and carries the `ds/dh = -h/s`
contribution; it is NOT an emitted Laurent table.

`noncomputable` on every real-valued definition (PI check angular-054-claude-02).
-/
import ModeOneData055
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPhysK2096

open Finset

/-- The height-dependent radius on the interior meridian. -/
noncomputable def sq096 (h : ℝ) : ℝ := Real.sqrt (1 - h ^ 2)

/-- `p = 1 - h^2`, the accepted weight. -/
noncomputable def p096 (h : ℝ) : ℝ := 1 - h ^ 2

/-! ### The four actual `Fin 24` matrices, read off the accepted 055 actions -/

noncomputable def matA096 (h : ℝ) (i j : Fin 24) : ℝ :=
  KWDensity055.A055 h (sq096 h) (Pi.single j 1) i

noncomputable def matD096 (h : ℝ) (i j : Fin 24) : ℝ :=
  KWDensity055.D055 h (sq096 h) (Pi.single j 1) i

noncomputable def matC096 (h : ℝ) (i j : Fin 24) : ℝ :=
  KWDensity055.Cphi055 h (sq096 h) (Pi.single j 1) i

/-- `Gamma` is the SIGNED skew action; its sign and transposes are preserved. -/
noncomputable def matG096 (h : ℝ) (i j : Fin 24) : ℝ :=
  KWDensity055.Gamma055 h (sq096 h) (Pi.single j 1) i

/-! ### The literal finite matrix products -/

/-- `B = Aᵀ D + (1/2) Aᵀ Γᵀ`. -/
noncomputable def B096 (h : ℝ) (i j : Fin 24) : ℝ :=
  (∑ k : Fin 24, matA096 h k i * matD096 h k j)
    + (1 / 2) * ∑ k : Fin 24, matA096 h k i * matG096 h j k

/-- `H = Dᵀ D + (Γ D + (Γ D)ᵀ)/2`. -/
noncomputable def H096 (h : ℝ) (i j : Fin 24) : ℝ :=
  (∑ k : Fin 24, matD096 h k i * matD096 h k j)
    + (1 / 2) * ((∑ k : Fin 24, matG096 h i k * matD096 h k j)
                 + ∑ k : Fin 24, matG096 h j k * matD096 h k i)

/-- `X = Aᵀ C`. -/
noncomputable def X096 (h : ℝ) (i j : Fin 24) : ℝ :=
  ∑ k : Fin 24, matA096 h k i * matC096 h k j

/-- `Y = Dᵀ C`. -/
noncomputable def Y096 (h : ℝ) (i j : Fin 24) : ℝ :=
  ∑ k : Fin 24, matD096 h k i * matC096 h k j

/-- `Z = Γ C`. -/
noncomputable def Z096 (h : ℝ) (i j : Fin 24) : ℝ :=
  ∑ k : Fin 24, matG096 h i k * matC096 h k j

/-! ### The two derivative-carrying blocks -/

/-- `R = H - B'`, an ACTUAL derivative along the square-root curve. -/
noncomputable def R096 (h : ℝ) (i j : Fin 24) : ℝ :=
  H096 h i j - deriv (fun t : ℝ => B096 t i j) h

/-- `S = -X' + Y - Yᵀ + Z`, with the same actual derivative. -/
noncomputable def S096 (h : ℝ) (i j : Fin 24) : ℝ :=
  -deriv (fun t : ℝ => X096 t i j) h + Y096 h i j - Y096 h j i + Z096 h i j

/-- The diagonal-corrected block `R + (4/p + 2) I`. -/
noncomputable def Rd096 (h : ℝ) (i j : Fin 24) : ℝ :=
  R096 h i j + (if i = j then 4 / p096 h + 2 else 0)

/-! ### The actual physical mode-two matrix on `Fin 48` -/

/-- Index of a `Fin 48` slot inside its 24-dimensional half. -/
noncomputable def half096 (a : Fin 48) : Fin 24 := ⟨a.val % 24, Nat.mod_lt _ (by norm_num)⟩

/-- `Kphys2 = [[R + (4/p+2) I, -2 S], [2 S, R + (4/p+2) I]]`, real coordinates
first.  Defined only through the actual actions and their actual derivatives. -/
noncomputable def Kphys2_096 (h : ℝ) (a b : Fin 48) : ℝ :=
  if a.val < 24 then
    (if b.val < 24 then Rd096 h (half096 a) (half096 b)
     else -2 * S096 h (half096 a) (half096 b))
  else
    (if b.val < 24 then 2 * S096 h (half096 a) (half096 b)
     else Rd096 h (half096 a) (half096 b))

/-- The literal quadratic form that P096 must bound. -/
noncomputable def physForm096 (h : ℝ) (z : Fin 48 → ℝ) : ℝ :=
  ∑ i : Fin 48, ∑ j : Fin 48, z i * Kphys2_096 h i j * z j

end KWPhysK2096

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Packet 095 : the ten remaining ORIGINAL raw mode-2 angular blocks

`K2Epair095 b h s i j` and `K2Equart095 b h s i j` are the LITERAL raw Laurent
entries of `channel051.kmat(2, block)` (n = 2, unnormalized columns,
`G24 = diag(1^8, 2^16)`, `G48 = diag(G24,G24)`, mass `(4/s^2+2) G`, `R = H - B'`,
`Smat = -Xmat' + Ymat - Ymat^T + Zmat`), written in the two free variables
`h` (height) and `s` (horizontal radius).  The ordered slots are

  pairs    b = 0..7 : [0,25] [1,24] [8,35] [9,34] [10,33] [11,32] [13,39] [15,37]
  quartets b = 0,1  : [17,19,45,47] [21,23,41,43]

`K2pair095` / `K2quartet095` specialise `s` to `Real.sqrt (1 - h^2)`.  No
positive answer is reconstructed here: these are the source entries themselves.
-/

set_option autoImplicit false

namespace KWRemaining095

/-- Literal raw entries of the eight ordered two-slot blocks. -/
noncomputable def K2Epair095 : ℕ → ℝ → ℝ → ℕ → ℕ → ℝ
  | 0, h, s, 0, 0 => ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2)
  | 0, h, s, 0, 1 => ((4:ℝ)) / (s^2)
  | 0, h, s, 1, 0 => ((4:ℝ)) / (s^2)
  | 0, h, s, 1, 1 => ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2)
  | 1, h, s, 0, 0 => ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2)
  | 1, h, s, 0, 1 => ((-4:ℝ)) / (s^2)
  | 1, h, s, 1, 0 => ((-4:ℝ)) / (s^2)
  | 1, h, s, 1, 1 => ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2)
  | 2, h, s, 0, 0 => ((4:ℝ) + (10:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2)
  | 2, h, s, 0, 1 => ((-8:ℝ)*h^2) / (s^2)
  | 2, h, s, 1, 0 => ((-8:ℝ)*h^2) / (s^2)
  | 2, h, s, 1, 1 => ((4:ℝ) + (10:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2)
  | 3, h, s, 0, 0 => ((4:ℝ) + (18:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2)
  | 3, h, s, 0, 1 => ((16:ℝ) + (-8:ℝ)*h^2) / (s^2)
  | 3, h, s, 1, 0 => ((16:ℝ) + (-8:ℝ)*h^2) / (s^2)
  | 3, h, s, 1, 1 => ((4:ℝ) + (18:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2)
  | 4, h, s, 0, 0 => ((4:ℝ) + (18:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2)
  | 4, h, s, 0, 1 => ((-16:ℝ) + (8:ℝ)*h^2) / (s^2)
  | 4, h, s, 1, 0 => ((-16:ℝ) + (8:ℝ)*h^2) / (s^2)
  | 4, h, s, 1, 1 => ((4:ℝ) + (18:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2)
  | 5, h, s, 0, 0 => ((4:ℝ) + (10:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2)
  | 5, h, s, 0, 1 => ((8:ℝ)*h^2) / (s^2)
  | 5, h, s, 1, 0 => ((8:ℝ)*h^2) / (s^2)
  | 5, h, s, 1, 1 => ((4:ℝ) + (10:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2)
  | 6, h, s, 0, 0 => ((20:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2)
  | 6, h, s, 0, 1 => ((-8:ℝ))
  | 6, h, s, 1, 0 => ((-8:ℝ))
  | 6, h, s, 1, 1 => ((20:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2)
  | 7, h, s, 0, 0 => ((20:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2)
  | 7, h, s, 0, 1 => ((8:ℝ))
  | 7, h, s, 1, 0 => ((8:ℝ))
  | 7, h, s, 1, 1 => ((20:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2)
  | _, _, _, _, _ => 0

/-- Literal raw entries of the two ordered four-slot blocks. -/
noncomputable def K2Equart095 : ℕ → ℝ → ℝ → ℕ → ℕ → ℝ
  | 0, h, s, 0, 0 => ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^6) / (h^2*s^2)
  | 0, h, s, 0, 1 => ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2)
  | 0, h, s, 0, 2 => ((8:ℝ))
  | 0, h, s, 0, 3 => ((0:ℝ))
  | 0, h, s, 1, 0 => ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2)
  | 0, h, s, 1, 1 => ((26:ℝ)*h^2 + (-24:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2)
  | 0, h, s, 1, 2 => ((0:ℝ))
  | 0, h, s, 1, 3 => ((16:ℝ) + (-8:ℝ)*h^2) / (s^2)
  | 0, h, s, 2, 0 => ((8:ℝ))
  | 0, h, s, 2, 1 => ((0:ℝ))
  | 0, h, s, 2, 2 => ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^6) / (h^2*s^2)
  | 0, h, s, 2, 3 => ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2)
  | 0, h, s, 3, 0 => ((0:ℝ))
  | 0, h, s, 3, 1 => ((16:ℝ) + (-8:ℝ)*h^2) / (s^2)
  | 0, h, s, 3, 2 => ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2)
  | 0, h, s, 3, 3 => ((26:ℝ)*h^2 + (-24:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2)
  | 1, h, s, 0, 0 => ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^6) / (h^2*s^2)
  | 1, h, s, 0, 1 => ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2)
  | 1, h, s, 0, 2 => ((-8:ℝ))
  | 1, h, s, 0, 3 => ((0:ℝ))
  | 1, h, s, 1, 0 => ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2)
  | 1, h, s, 1, 1 => ((26:ℝ)*h^2 + (-24:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2)
  | 1, h, s, 1, 2 => ((0:ℝ))
  | 1, h, s, 1, 3 => ((-16:ℝ) + (8:ℝ)*h^2) / (s^2)
  | 1, h, s, 2, 0 => ((-8:ℝ))
  | 1, h, s, 2, 1 => ((0:ℝ))
  | 1, h, s, 2, 2 => ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^6) / (h^2*s^2)
  | 1, h, s, 2, 3 => ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2)
  | 1, h, s, 3, 0 => ((0:ℝ))
  | 1, h, s, 3, 1 => ((-16:ℝ) + (8:ℝ)*h^2) / (s^2)
  | 1, h, s, 3, 2 => ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2)
  | 1, h, s, 3, 3 => ((26:ℝ)*h^2 + (-24:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2)
  | _, _, _, _, _ => 0

/-- The eight original pair blocks at `s = sqrt (1 - h^2)`. -/
noncomputable def K2pair095 (b : Fin 8) (h : ℝ) (i j : Fin 2) : ℝ :=
  K2Epair095 b.val h (Real.sqrt (1 - h ^ 2)) i.val j.val

/-- The two original quartet blocks at `s = sqrt (1 - h^2)`. -/
noncomputable def K2quartet095 (b : Fin 2) (h : ℝ) (i j : Fin 4) : ℝ :=
  K2Equart095 b.val h (Real.sqrt (1 - h ^ 2)) i.val j.val

theorem KeP095_0_0_0 (h s : ℝ) : K2Epair095 0 h s 0 0 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2) := rfl
theorem KbP095_0_0_0 (h : ℝ) : K2pair095 0 h 0 0 = K2Epair095 0 h (Real.sqrt (1 - h ^ 2)) 0 0 := rfl
theorem KeP095_0_0_1 (h s : ℝ) : K2Epair095 0 h s 0 1 = ((4:ℝ)) / (s^2) := rfl
theorem KbP095_0_0_1 (h : ℝ) : K2pair095 0 h 0 1 = K2Epair095 0 h (Real.sqrt (1 - h ^ 2)) 0 1 := rfl
theorem KeP095_0_1_0 (h s : ℝ) : K2Epair095 0 h s 1 0 = ((4:ℝ)) / (s^2) := rfl
theorem KbP095_0_1_0 (h : ℝ) : K2pair095 0 h 1 0 = K2Epair095 0 h (Real.sqrt (1 - h ^ 2)) 1 0 := rfl
theorem KeP095_0_1_1 (h s : ℝ) : K2Epair095 0 h s 1 1 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2) := rfl
theorem KbP095_0_1_1 (h : ℝ) : K2pair095 0 h 1 1 = K2Epair095 0 h (Real.sqrt (1 - h ^ 2)) 1 1 := rfl
theorem KeP095_1_0_0 (h s : ℝ) : K2Epair095 1 h s 0 0 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2) := rfl
theorem KbP095_1_0_0 (h : ℝ) : K2pair095 1 h 0 0 = K2Epair095 1 h (Real.sqrt (1 - h ^ 2)) 0 0 := rfl
theorem KeP095_1_0_1 (h s : ℝ) : K2Epair095 1 h s 0 1 = ((-4:ℝ)) / (s^2) := rfl
theorem KbP095_1_0_1 (h : ℝ) : K2pair095 1 h 0 1 = K2Epair095 1 h (Real.sqrt (1 - h ^ 2)) 0 1 := rfl
theorem KeP095_1_1_0 (h s : ℝ) : K2Epair095 1 h s 1 0 = ((-4:ℝ)) / (s^2) := rfl
theorem KbP095_1_1_0 (h : ℝ) : K2pair095 1 h 1 0 = K2Epair095 1 h (Real.sqrt (1 - h ^ 2)) 1 0 := rfl
theorem KeP095_1_1_1 (h s : ℝ) : K2Epair095 1 h s 1 1 = ((2:ℝ) + (3:ℝ)*h^2) / (h^2*s^2) := rfl
theorem KbP095_1_1_1 (h : ℝ) : K2pair095 1 h 1 1 = K2Epair095 1 h (Real.sqrt (1 - h ^ 2)) 1 1 := rfl
theorem KeP095_2_0_0 (h s : ℝ) : K2Epair095 2 h s 0 0 = ((4:ℝ) + (10:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2) := rfl
theorem KbP095_2_0_0 (h : ℝ) : K2pair095 2 h 0 0 = K2Epair095 2 h (Real.sqrt (1 - h ^ 2)) 0 0 := rfl
theorem KeP095_2_0_1 (h s : ℝ) : K2Epair095 2 h s 0 1 = ((-8:ℝ)*h^2) / (s^2) := rfl
theorem KbP095_2_0_1 (h : ℝ) : K2pair095 2 h 0 1 = K2Epair095 2 h (Real.sqrt (1 - h ^ 2)) 0 1 := rfl
theorem KeP095_2_1_0 (h s : ℝ) : K2Epair095 2 h s 1 0 = ((-8:ℝ)*h^2) / (s^2) := rfl
theorem KbP095_2_1_0 (h : ℝ) : K2pair095 2 h 1 0 = K2Epair095 2 h (Real.sqrt (1 - h ^ 2)) 1 0 := rfl
theorem KeP095_2_1_1 (h s : ℝ) : K2Epair095 2 h s 1 1 = ((4:ℝ) + (10:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2) := rfl
theorem KbP095_2_1_1 (h : ℝ) : K2pair095 2 h 1 1 = K2Epair095 2 h (Real.sqrt (1 - h ^ 2)) 1 1 := rfl
theorem KeP095_3_0_0 (h s : ℝ) : K2Epair095 3 h s 0 0 = ((4:ℝ) + (18:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2) := rfl
theorem KbP095_3_0_0 (h : ℝ) : K2pair095 3 h 0 0 = K2Epair095 3 h (Real.sqrt (1 - h ^ 2)) 0 0 := rfl
theorem KeP095_3_0_1 (h s : ℝ) : K2Epair095 3 h s 0 1 = ((16:ℝ) + (-8:ℝ)*h^2) / (s^2) := rfl
theorem KbP095_3_0_1 (h : ℝ) : K2pair095 3 h 0 1 = K2Epair095 3 h (Real.sqrt (1 - h ^ 2)) 0 1 := rfl
theorem KeP095_3_1_0 (h s : ℝ) : K2Epair095 3 h s 1 0 = ((16:ℝ) + (-8:ℝ)*h^2) / (s^2) := rfl
theorem KbP095_3_1_0 (h : ℝ) : K2pair095 3 h 1 0 = K2Epair095 3 h (Real.sqrt (1 - h ^ 2)) 1 0 := rfl
theorem KeP095_3_1_1 (h s : ℝ) : K2Epair095 3 h s 1 1 = ((4:ℝ) + (18:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2) := rfl
theorem KbP095_3_1_1 (h : ℝ) : K2pair095 3 h 1 1 = K2Epair095 3 h (Real.sqrt (1 - h ^ 2)) 1 1 := rfl
theorem KeP095_4_0_0 (h s : ℝ) : K2Epair095 4 h s 0 0 = ((4:ℝ) + (18:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2) := rfl
theorem KbP095_4_0_0 (h : ℝ) : K2pair095 4 h 0 0 = K2Epair095 4 h (Real.sqrt (1 - h ^ 2)) 0 0 := rfl
theorem KeP095_4_0_1 (h s : ℝ) : K2Epair095 4 h s 0 1 = ((-16:ℝ) + (8:ℝ)*h^2) / (s^2) := rfl
theorem KbP095_4_0_1 (h : ℝ) : K2pair095 4 h 0 1 = K2Epair095 4 h (Real.sqrt (1 - h ^ 2)) 0 1 := rfl
theorem KeP095_4_1_0 (h s : ℝ) : K2Epair095 4 h s 1 0 = ((-16:ℝ) + (8:ℝ)*h^2) / (s^2) := rfl
theorem KbP095_4_1_0 (h : ℝ) : K2pair095 4 h 1 0 = K2Epair095 4 h (Real.sqrt (1 - h ^ 2)) 1 0 := rfl
theorem KeP095_4_1_1 (h s : ℝ) : K2Epair095 4 h s 1 1 = ((4:ℝ) + (18:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2) := rfl
theorem KbP095_4_1_1 (h : ℝ) : K2pair095 4 h 1 1 = K2Epair095 4 h (Real.sqrt (1 - h ^ 2)) 1 1 := rfl
theorem KeP095_5_0_0 (h s : ℝ) : K2Epair095 5 h s 0 0 = ((4:ℝ) + (10:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2) := rfl
theorem KbP095_5_0_0 (h : ℝ) : K2pair095 5 h 0 0 = K2Epair095 5 h (Real.sqrt (1 - h ^ 2)) 0 0 := rfl
theorem KeP095_5_0_1 (h s : ℝ) : K2Epair095 5 h s 0 1 = ((8:ℝ)*h^2) / (s^2) := rfl
theorem KbP095_5_0_1 (h : ℝ) : K2pair095 5 h 0 1 = K2Epair095 5 h (Real.sqrt (1 - h ^ 2)) 0 1 := rfl
theorem KeP095_5_1_0 (h s : ℝ) : K2Epair095 5 h s 1 0 = ((8:ℝ)*h^2) / (s^2) := rfl
theorem KbP095_5_1_0 (h : ℝ) : K2pair095 5 h 1 0 = K2Epair095 5 h (Real.sqrt (1 - h ^ 2)) 1 0 := rfl
theorem KeP095_5_1_1 (h s : ℝ) : K2Epair095 5 h s 1 1 = ((4:ℝ) + (10:ℝ)*h^2 + (-4:ℝ)*h^4) / (h^2*s^2) := rfl
theorem KbP095_5_1_1 (h : ℝ) : K2pair095 5 h 1 1 = K2Epair095 5 h (Real.sqrt (1 - h ^ 2)) 1 1 := rfl
theorem KeP095_6_0_0 (h s : ℝ) : K2Epair095 6 h s 0 0 = ((20:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2) := rfl
theorem KbP095_6_0_0 (h : ℝ) : K2pair095 6 h 0 0 = K2Epair095 6 h (Real.sqrt (1 - h ^ 2)) 0 0 := rfl
theorem KeP095_6_0_1 (h s : ℝ) : K2Epair095 6 h s 0 1 = ((-8:ℝ)) := rfl
theorem KbP095_6_0_1 (h : ℝ) : K2pair095 6 h 0 1 = K2Epair095 6 h (Real.sqrt (1 - h ^ 2)) 0 1 := rfl
theorem KeP095_6_1_0 (h s : ℝ) : K2Epair095 6 h s 1 0 = ((-8:ℝ)) := rfl
theorem KbP095_6_1_0 (h : ℝ) : K2pair095 6 h 1 0 = K2Epair095 6 h (Real.sqrt (1 - h ^ 2)) 1 0 := rfl
theorem KeP095_6_1_1 (h s : ℝ) : K2Epair095 6 h s 1 1 = ((20:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2) := rfl
theorem KbP095_6_1_1 (h : ℝ) : K2pair095 6 h 1 1 = K2Epair095 6 h (Real.sqrt (1 - h ^ 2)) 1 1 := rfl
theorem KeP095_7_0_0 (h s : ℝ) : K2Epair095 7 h s 0 0 = ((20:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2) := rfl
theorem KbP095_7_0_0 (h : ℝ) : K2pair095 7 h 0 0 = K2Epair095 7 h (Real.sqrt (1 - h ^ 2)) 0 0 := rfl
theorem KeP095_7_0_1 (h s : ℝ) : K2Epair095 7 h s 0 1 = ((8:ℝ)) := rfl
theorem KbP095_7_0_1 (h : ℝ) : K2pair095 7 h 0 1 = K2Epair095 7 h (Real.sqrt (1 - h ^ 2)) 0 1 := rfl
theorem KeP095_7_1_0 (h s : ℝ) : K2Epair095 7 h s 1 0 = ((8:ℝ)) := rfl
theorem KbP095_7_1_0 (h : ℝ) : K2pair095 7 h 1 0 = K2Epair095 7 h (Real.sqrt (1 - h ^ 2)) 1 0 := rfl
theorem KeP095_7_1_1 (h s : ℝ) : K2Epair095 7 h s 1 1 = ((20:ℝ)*h^2 + (-12:ℝ)*h^4) / (h^2*s^2) := rfl
theorem KbP095_7_1_1 (h : ℝ) : K2pair095 7 h 1 1 = K2Epair095 7 h (Real.sqrt (1 - h ^ 2)) 1 1 := rfl
theorem KeQ095_0_0_0 (h s : ℝ) : K2Equart095 0 h s 0 0 = ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem KbQ095_0_0_0 (h : ℝ) : K2quartet095 0 h 0 0 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 0 0 := rfl
theorem KeQ095_0_0_1 (h s : ℝ) : K2Equart095 0 h s 0 1 = ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem KbQ095_0_0_1 (h : ℝ) : K2quartet095 0 h 0 1 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 0 1 := rfl
theorem KeQ095_0_0_2 (h s : ℝ) : K2Equart095 0 h s 0 2 = ((8:ℝ)) := rfl
theorem KbQ095_0_0_2 (h : ℝ) : K2quartet095 0 h 0 2 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 0 2 := rfl
theorem KeQ095_0_0_3 (h s : ℝ) : K2Equart095 0 h s 0 3 = ((0:ℝ)) := rfl
theorem KbQ095_0_0_3 (h : ℝ) : K2quartet095 0 h 0 3 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 0 3 := rfl
theorem KeQ095_0_1_0 (h s : ℝ) : K2Equart095 0 h s 1 0 = ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem KbQ095_0_1_0 (h : ℝ) : K2quartet095 0 h 1 0 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 1 0 := rfl
theorem KeQ095_0_1_1 (h s : ℝ) : K2Equart095 0 h s 1 1 = ((26:ℝ)*h^2 + (-24:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem KbQ095_0_1_1 (h : ℝ) : K2quartet095 0 h 1 1 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 1 1 := rfl
theorem KeQ095_0_1_2 (h s : ℝ) : K2Equart095 0 h s 1 2 = ((0:ℝ)) := rfl
theorem KbQ095_0_1_2 (h : ℝ) : K2quartet095 0 h 1 2 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 1 2 := rfl
theorem KeQ095_0_1_3 (h s : ℝ) : K2Equart095 0 h s 1 3 = ((16:ℝ) + (-8:ℝ)*h^2) / (s^2) := rfl
theorem KbQ095_0_1_3 (h : ℝ) : K2quartet095 0 h 1 3 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 1 3 := rfl
theorem KeQ095_0_2_0 (h s : ℝ) : K2Equart095 0 h s 2 0 = ((8:ℝ)) := rfl
theorem KbQ095_0_2_0 (h : ℝ) : K2quartet095 0 h 2 0 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 2 0 := rfl
theorem KeQ095_0_2_1 (h s : ℝ) : K2Equart095 0 h s 2 1 = ((0:ℝ)) := rfl
theorem KbQ095_0_2_1 (h : ℝ) : K2quartet095 0 h 2 1 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 2 1 := rfl
theorem KeQ095_0_2_2 (h s : ℝ) : K2Equart095 0 h s 2 2 = ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem KbQ095_0_2_2 (h : ℝ) : K2quartet095 0 h 2 2 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 2 2 := rfl
theorem KeQ095_0_2_3 (h s : ℝ) : K2Equart095 0 h s 2 3 = ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem KbQ095_0_2_3 (h : ℝ) : K2quartet095 0 h 2 3 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 2 3 := rfl
theorem KeQ095_0_3_0 (h s : ℝ) : K2Equart095 0 h s 3 0 = ((0:ℝ)) := rfl
theorem KbQ095_0_3_0 (h : ℝ) : K2quartet095 0 h 3 0 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 3 0 := rfl
theorem KeQ095_0_3_1 (h s : ℝ) : K2Equart095 0 h s 3 1 = ((16:ℝ) + (-8:ℝ)*h^2) / (s^2) := rfl
theorem KbQ095_0_3_1 (h : ℝ) : K2quartet095 0 h 3 1 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 3 1 := rfl
theorem KeQ095_0_3_2 (h s : ℝ) : K2Equart095 0 h s 3 2 = ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem KbQ095_0_3_2 (h : ℝ) : K2quartet095 0 h 3 2 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 3 2 := rfl
theorem KeQ095_0_3_3 (h s : ℝ) : K2Equart095 0 h s 3 3 = ((26:ℝ)*h^2 + (-24:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem KbQ095_0_3_3 (h : ℝ) : K2quartet095 0 h 3 3 = K2Equart095 0 h (Real.sqrt (1 - h ^ 2)) 3 3 := rfl
theorem KeQ095_1_0_0 (h s : ℝ) : K2Equart095 1 h s 0 0 = ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem KbQ095_1_0_0 (h : ℝ) : K2quartet095 1 h 0 0 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 0 0 := rfl
theorem KeQ095_1_0_1 (h s : ℝ) : K2Equart095 1 h s 0 1 = ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem KbQ095_1_0_1 (h : ℝ) : K2quartet095 1 h 0 1 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 0 1 := rfl
theorem KeQ095_1_0_2 (h s : ℝ) : K2Equart095 1 h s 0 2 = ((-8:ℝ)) := rfl
theorem KbQ095_1_0_2 (h : ℝ) : K2quartet095 1 h 0 2 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 0 2 := rfl
theorem KeQ095_1_0_3 (h s : ℝ) : K2Equart095 1 h s 0 3 = ((0:ℝ)) := rfl
theorem KbQ095_1_0_3 (h : ℝ) : K2quartet095 1 h 0 3 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 0 3 := rfl
theorem KeQ095_1_1_0 (h s : ℝ) : K2Equart095 1 h s 1 0 = ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem KbQ095_1_1_0 (h : ℝ) : K2quartet095 1 h 1 0 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 1 0 := rfl
theorem KeQ095_1_1_1 (h s : ℝ) : K2Equart095 1 h s 1 1 = ((26:ℝ)*h^2 + (-24:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem KbQ095_1_1_1 (h : ℝ) : K2quartet095 1 h 1 1 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 1 1 := rfl
theorem KeQ095_1_1_2 (h s : ℝ) : K2Equart095 1 h s 1 2 = ((0:ℝ)) := rfl
theorem KbQ095_1_1_2 (h : ℝ) : K2quartet095 1 h 1 2 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 1 2 := rfl
theorem KeQ095_1_1_3 (h s : ℝ) : K2Equart095 1 h s 1 3 = ((-16:ℝ) + (8:ℝ)*h^2) / (s^2) := rfl
theorem KbQ095_1_1_3 (h : ℝ) : K2quartet095 1 h 1 3 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 1 3 := rfl
theorem KeQ095_1_2_0 (h s : ℝ) : K2Equart095 1 h s 2 0 = ((-8:ℝ)) := rfl
theorem KbQ095_1_2_0 (h : ℝ) : K2quartet095 1 h 2 0 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 2 0 := rfl
theorem KeQ095_1_2_1 (h s : ℝ) : K2Equart095 1 h s 2 1 = ((0:ℝ)) := rfl
theorem KbQ095_1_2_1 (h : ℝ) : K2quartet095 1 h 2 1 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 2 1 := rfl
theorem KeQ095_1_2_2 (h s : ℝ) : K2Equart095 1 h s 2 2 = ((4:ℝ) + (12:ℝ)*h^2 + (-8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem KbQ095_1_2_2 (h : ℝ) : K2quartet095 1 h 2 2 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 2 2 := rfl
theorem KeQ095_1_2_3 (h s : ℝ) : K2Equart095 1 h s 2 3 = ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem KbQ095_1_2_3 (h : ℝ) : K2quartet095 1 h 2 3 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 2 3 := rfl
theorem KeQ095_1_3_0 (h s : ℝ) : K2Equart095 1 h s 3 0 = ((0:ℝ)) := rfl
theorem KbQ095_1_3_0 (h : ℝ) : K2quartet095 1 h 3 0 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 3 0 := rfl
theorem KeQ095_1_3_1 (h s : ℝ) : K2Equart095 1 h s 3 1 = ((-16:ℝ) + (8:ℝ)*h^2) / (s^2) := rfl
theorem KbQ095_1_3_1 (h : ℝ) : K2quartet095 1 h 3 1 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 3 1 := rfl
theorem KeQ095_1_3_2 (h s : ℝ) : K2Equart095 1 h s 3 2 = ((-8:ℝ)*h^3*s + (8:ℝ)*h^5*s) / (h^2*s^2) := rfl
theorem KbQ095_1_3_2 (h : ℝ) : K2quartet095 1 h 3 2 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 3 2 := rfl
theorem KeQ095_1_3_3 (h s : ℝ) : K2Equart095 1 h s 3 3 = ((26:ℝ)*h^2 + (-24:ℝ)*h^4 + (8:ℝ)*h^6) / (h^2*s^2) := rfl
theorem KbQ095_1_3_3 (h : ℝ) : K2quartet095 1 h 3 3 = K2Equart095 1 h (Real.sqrt (1 - h ^ 2)) 3 3 := rfl

end KWRemaining095

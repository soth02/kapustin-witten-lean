/-
Packet 093 LANE A — the ACTUAL all-angle high-mode pole law.

For every ORIGINAL `Mode084 n p r` with integer `n ≥ 2`, the actual value of the
angular trace at the north pole vanishes identically as a complex 24-vector.

The argument is the full rotation law, not its half turn.  `Mode084 n p r`
evaluated at the north pole says that for EVERY angle `θ`

    z i = Uc066 θ z i * Phase066 (n * θ),        z := X070 p.1 p.2 r north092,

with the ORIGINAL frame angle `θ` inside `Uc066` and the integer index only in
the scalar phase `Phase066 (n θ)` — exactly the frozen `Xi084` convention.
Differentiating that identity at `θ = 0` (the left side is constant in `θ`) gives
the literal pole derivative equation

    Jc066 z + (n * I) • z = 0,   i.e.   Jc066 z = c • z,  c = -(n * I).

The literal generator satisfies the cubic `J³ = -J` (accepted `J065_cube065`,
transported to the complex slots through `Jc066_apply066`), and `Jc066` is
complex-linear (accepted `Jc066_smul_complex066`), so iterating gives

    c³ • z = -(c • z),   hence   (c³ + c) • z = 0,   c³ + c = (n³ - n) * I.

`n ≥ 2` makes `n³ - n = n(n-1)(n+1)` nonzero, so `z = 0`.  The exceptional
frequencies `n = 0` and `n = 1` are exactly the integer roots of `n³ - n`; the
companion `ControlA093` exhibits why the argument genuinely cannot run there and
why the half turn alone is too weak.

No sign, bound, integrability, collar or reconstruction statement is used or
produced here.
-/
import ZeroPole092
import FullFlow066

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace KWHighPole093

open KWInteger084
open KWActual070
open KWPole066
open KWPole065
open KWZeroPole092

/-! ### 1. The complex cubic of the literal generator. -/

theorem complexify066_neg093 (u v : Fin 24 → ℝ) :
    complexify066 (-u) (-v) = -(complexify066 u v) := by
  funext i
  simp only [complexify066, Pi.neg_apply, Complex.ofReal_neg]
  ring

/-- `Jc066³ = -Jc066` on the complex slots: the accepted real cubic `J065_cube065`
transported coordinatewise through `Jc066_apply066`. -/
theorem Jc066_cube093 (z : Fin 24 → ℂ) :
    Jc066 (Jc066 (Jc066 z)) = -(Jc066 z) := by
  rw [Jc066_apply066 (Jc066 (Jc066 z))]
  simp only [Jc066_re066, Jc066_im066]
  rw [J065_cube065, J065_cube065, complexify066_neg093, ← Jc066_apply066]

/-! ### 2. The ORIGINAL all-angle mode identity at the north pole. -/

/-- The actual mode law at the north pole, at EVERY angle `θ`.  The frame rotation
is at the original angle `θ`; `n` sits only in the scalar phase. -/
theorem pole_allAngle093 (n : ℤ) (p : Pair084) (r : ℝ) (hm : Mode084 n p r)
    (θ : ℝ) (i : Fin 24) :
    poleValue092 p r i = Uc066 θ (poleValue092 p r) i * Phase066 ((n : ℝ) * θ) := by
  have h := hm north092 north092_unit north092_pos θ
  rw [rot070_north092] at h
  exact congrFun h i

/-! ### 3. The literal pole derivative equation at `θ = 0`. -/

theorem hasDerivAt_phase093 (n : ℤ) :
    HasDerivAt (fun θ : ℝ => Phase066 ((n : ℝ) * θ)) ((n : ℂ) * Complex.I) 0 := by
  have h1 : HasDerivAt (fun θ : ℝ => (n : ℝ) * θ) ((n : ℝ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ))
  have h3 : HasDerivAt (fun θ : ℝ => (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I)
      (((n : ℝ) : ℂ) * Complex.I) 0 := (h1.ofReal_comp).mul_const Complex.I
  have h4 := h3.cexp
  have hv : Complex.exp ((((n : ℝ) * (0 : ℝ) : ℝ) : ℂ) * Complex.I)
      * (((n : ℝ) : ℂ) * Complex.I) = (n : ℂ) * Complex.I := by
    norm_num
  rw [hv] at h4
  exact h4

/-- **The literal pole derivative equation.**  Differentiating the all-angle mode
identity at `θ = 0`. -/
theorem pole_deriv_eq093 (n : ℤ) (p : Pair084) (r : ℝ) (hm : Mode084 n p r)
    (i : Fin 24) :
    Jc066 (poleValue092 p r) i + poleValue092 p r i * ((n : ℂ) * Complex.I) = 0 := by
  set z := poleValue092 p r with hz
  have hU : HasDerivAt (fun θ : ℝ => Uc066 θ z i) (Jc066 (Uc066 0 z) i) 0 :=
    hasDerivAt_Uc066_coord066 0 z i
  have hP := hasDerivAt_phase093 n
  have hprod : HasDerivAt (fun θ : ℝ => Uc066 θ z i * Phase066 ((n : ℝ) * θ))
      (Jc066 (Uc066 0 z) i * Phase066 ((n : ℝ) * 0)
        + Uc066 0 z i * ((n : ℂ) * Complex.I)) 0 := hU.mul hP
  have hsimp : Jc066 (Uc066 0 z) i * Phase066 ((n : ℝ) * 0)
      + Uc066 0 z i * ((n : ℂ) * Complex.I)
      = Jc066 z i + z i * ((n : ℂ) * Complex.I) := by
    rw [Uc066_zero066]
    norm_num [Phase066]
  rw [hsimp] at hprod
  have hconst : HasDerivAt (fun θ : ℝ => Uc066 θ z i * Phase066 ((n : ℝ) * θ)) 0 0 := by
    have hfun : (fun θ : ℝ => Uc066 θ z i * Phase066 ((n : ℝ) * θ)) = fun _ : ℝ => z i := by
      funext θ
      exact (pole_allAngle093 n p r hm θ i).symm
    rw [hfun]
    exact hasDerivAt_const 0 (z i)
  exact hprod.unique hconst

/-- The pole derivative equation in eigenvector form. -/
theorem pole_smul093 (n : ℤ) (p : Pair084) (r : ℝ) (hm : Mode084 n p r) :
    Jc066 (poleValue092 p r) = (-((n : ℂ) * Complex.I)) • poleValue092 p r := by
  funext i
  have h := pole_deriv_eq093 n p r hm i
  rw [Pi.smul_apply, smul_eq_mul]
  linear_combination h

/-! ### 4. The cubic collapse and the high-mode pole law. -/

/-- **Packet 093 lane A primary target.**  The ORIGINAL high-mode pole value is
zero as a complex 24-vector.  Only the original core-free mode hypothesis and
`2 ≤ n` are assumed. -/
theorem highPole093 (n : ℤ) (p : Pair084) (r : ℝ) (hn : 2 ≤ n)
    (hm : Mode084 n p r) :
    poleValue092 p r = 0 := by
  set z := poleValue092 p r with hz
  set c : ℂ := -((n : ℂ) * Complex.I) with hc
  have h1 : Jc066 z = c • z := pole_smul093 n p r hm
  have h2 : Jc066 (Jc066 z) = c • (c • z) := by
    rw [h1, Jc066_smul_complex066, h1]
  have h3 : Jc066 (Jc066 (Jc066 z)) = c • (c • (c • z)) := by
    rw [h1, Jc066_smul_complex066, Jc066_smul_complex066, h2]
  have hcube : c • (c • (c • z)) = -(c • z) := by
    rw [← h3, Jc066_cube093, h1]
  have e1 : c • (c • (c • z)) = (c ^ 3) • z := by
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have hc3 : (c ^ 3) • z = (-c) • z := by
    rw [neg_smul, ← e1]
    exact hcube
  have hz0 : (c ^ 3 + c) • z = 0 := by
    rw [add_smul, hc3, ← add_smul]
    simp
  have hne : c ^ 3 + c ≠ 0 := by
    have hexp : c ^ 3 + c = ((n : ℂ) ^ 3 - (n : ℂ)) * Complex.I := by
      rw [hc]
      linear_combination (-((n : ℂ) ^ 3) * Complex.I) * Complex.I_sq
    rw [hexp]
    refine mul_ne_zero ?_ Complex.I_ne_zero
    have hn0 : (0 : ℤ) < n := by linarith
    have hn2 : (0 : ℤ) < n ^ 2 - 1 := by nlinarith
    have hpos : (0 : ℤ) < n ^ 3 - n := by nlinarith
    have hint : (n ^ 3 - n : ℤ) ≠ 0 := ne_of_gt hpos
    have hcast : ((n ^ 3 - n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hint
    push_cast at hcast
    exact hcast
  rcases smul_eq_zero.mp hz0 with h | h
  · exact absurd h hne
  · exact h

end KWHighPole093

#check @KWHighPole093.highPole093
#print axioms KWHighPole093.highPole093

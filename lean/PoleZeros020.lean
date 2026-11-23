/-
Job zero-pole-rates-020 — module 1: THE ACTUAL POLE ZEROS ON THE PRECISE SET `Z`.

Accepted input (read-only): `pole_fixed019` / `pole_frame_fixed019` say that on the
actual winding-zero mode law `Mode084 0 q r` the LITERAL pole value
`X070 q.1 q.2 r northPole019` is fixed by the whole fibre action `Xi084 0 θ` at
EVERY angle `θ`.  019 explicitly does NOT claim the vanishing of `Z`.

This module derives it.  At `m = 0` the scalar phase `Phase066 0` is `1`, so the
all-angle law is exactly `Uc066 θ V = V`, hence on BOTH real halves
`U065 θ x = x` for every `θ`, where `U065 φ = 1 + sin φ · J065 + (1 - cos φ) · J065²`.

THE DISCRIMINATOR IS A SINGLE ANGLE.  At `θ = π` we have `sin π = 0` and
`1 - cos π = 2`, so the all-angle law collapses to `J065 (J065 x) = 0` — no
limit, no rate, no integrability and no sign premise.  The sparse generator
`J065` reads slots 21,22,23 / -12,-13,-14 / 9,10,11 / -0,-1,-2 into rows
0,1,2 / 9,10,11 / 12,13,14 / 21,22,23 and is zero on every other row, so
`J065²` is literally `-1` on

    Z = {0,1,2, 9,10,11, 12,13,14, 21,22,23}

and `0` off it.  `J065² x = 0` therefore forces `x` to vanish EXACTLY on `Z`
and says nothing at all about the complement `K = {3..8, 15..20}` — the
sharpness fixture in the controls module exhibits a nonzero fixed vector
supported in `K`.
-/
import PoleFixed019

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWPoleRates020

open KWInteger084 KWActual070 KWPassage019
open KWPole065 KWPole066

/-! ### 0. The precise vanishing set. -/

/-- **The precise pole-vanishing set `Z`.**  Exactly the twelve rows on which the
sparse rotation generator `J065` is nonzero. -/
noncomputable def Zset020 : Finset (Fin 24) := {0, 1, 2, 9, 10, 11, 12, 13, 14, 21, 22, 23}

/-- The complementary permitted set `K`; NOTHING here forces these to vanish. -/
noncomputable def Kset020 : Finset (Fin 24) := {3, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20}

theorem Zset_card020 : Zset020.card = 12 := by decide

theorem Kset_card020 : Kset020.card = 12 := by decide

theorem ZK_disjoint020 : Disjoint Zset020 Kset020 := by decide

theorem ZK_union020 : Zset020 ∪ Kset020 = Finset.univ := by decide

/-! ### 1. The winding-zero phase is trivial, so the law is a pure frame law. -/

/-- The literal pole value of the actual trace at the north pole. -/
def poleVec020 (q : Pair084) (r : ℝ) : Fin 24 → ℂ :=
  X070 q.1 q.2 r northPole019

/-- **All-angle frame law.**  At `m = 0` the accepted fixed-space law is exactly
`Uc066 θ V = V`, for every angle `θ`. -/
theorem uc_fixed020 (q : Pair084) (r : ℝ) (hm : Mode084 0 q r) (θ : ℝ) :
    Uc066 θ (poleVec020 q r) = poleVec020 q r := by
  funext i
  have h := pole_frame_fixed019 q r hm θ i
  simpa [Phase066] using h

/-- The real half of the all-angle frame law. -/
theorem u_re_fixed020 (q : Pair084) (r : ℝ) (hm : Mode084 0 q r) (θ : ℝ) :
    U065 θ (re066 (poleVec020 q r)) = re066 (poleVec020 q r) := by
  rw [← Uc066_re066, uc_fixed020 q r hm θ]

/-- The imaginary half of the all-angle frame law. -/
theorem u_im_fixed020 (q : Pair084) (r : ℝ) (hm : Mode084 0 q r) (θ : ℝ) :
    U065 θ (im066 (poleVec020 q r)) = im066 (poleVec020 q r) := by
  rw [← Uc066_im066, uc_fixed020 q r hm θ]

/-! ### 2. THE DISCRIMINATOR: the single angle `θ = π` collapses the law. -/

/-- **The one-angle collapse.**  `U065 π = 1 + 2·J065²`, so a vector fixed at the
single angle `π` is annihilated by `J065²`.  (Only `Real.sin_pi` / `Real.cos_pi`.) -/
theorem Jsq_zero020 (x : Fin 24 → ℝ) (hx : U065 Real.pi x = x) (a : Fin 24) :
    J065 (J065 x) a = 0 := by
  have h : x a + Real.sin Real.pi * J065 x a
      + (1 - Real.cos Real.pi) * J065 (J065 x) a = x a := congrFun hx a
  rw [Real.sin_pi, Real.cos_pi] at h
  linarith

/-- **The sparse row identity.**  `J065²` acts as `-1` on EVERY row of `Z`.
Each of the twelve cases is a definitional unfolding of the sparse table. -/
theorem Jsq_row020 (x : Fin 24 → ℝ) (j : Fin 24) (hj : j ∈ Zset020) :
    J065 (J065 x) j = - x j := by
  fin_cases hj <;> rfl

/-- `J065² x = 0` forces `x` to vanish on `Z`. -/
theorem coord_zero_on_Z020 (x : Fin 24 → ℝ) (hx : U065 Real.pi x = x)
    (j : Fin 24) (hj : j ∈ Zset020) : x j = 0 := by
  have h1 := Jsq_zero020 x hx j
  have h2 := Jsq_row020 x j hj
  linarith

/-! ### 3. THE DELIVERED POLE ZEROS, both halves, exactly on `Z`. -/

/-- **Pole zeros, real half.** -/
theorem pole_zero_re020 (q : Pair084) (r : ℝ) (hm : Mode084 0 q r)
    (j : Fin 24) (hj : j ∈ Zset020) :
    (X070 q.1 q.2 r northPole019 j).re = 0 :=
  coord_zero_on_Z020 (re066 (poleVec020 q r)) (u_re_fixed020 q r hm Real.pi) j hj

/-- **Pole zeros, imaginary half.** -/
theorem pole_zero_im020 (q : Pair084) (r : ℝ) (hm : Mode084 0 q r)
    (j : Fin 24) (hj : j ∈ Zset020) :
    (X070 q.1 q.2 r northPole019 j).im = 0 :=
  coord_zero_on_Z020 (im066 (poleVec020 q r)) (u_im_fixed020 q r hm Real.pi) j hj

/-- **THE PRIMARY ZERO CLAUSE.**  On the original core pair, positive radius and
the actual winding-zero mode law, BOTH the real and the imaginary actual pole
coordinates vanish on exactly `Z`.  (`hr` is the literal primary-event
positivity hypothesis; see `pole_zeros_all_r020` for the version without it.) -/
theorem pole_zeros020 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    ∀ j ∈ Zset020,
      (X070 q.1 q.2 r northPole019 j).re = 0 ∧
      (X070 q.1 q.2 r northPole019 j).im = 0 :=
  fun j hj => ⟨pole_zero_re020 q r hm j hj, pole_zero_im020 q r hm j hj⟩

/-- The same conclusion with NEITHER `PairCore084` nor `0 < r` used: the
fixed-space argument is purely algebraic. -/
theorem pole_zeros_all_r020 (q : Pair084) (r : ℝ) (hm : Mode084 0 q r) :
    ∀ j ∈ Zset020,
      (X070 q.1 q.2 r northPole019 j).re = 0 ∧
      (X070 q.1 q.2 r northPole019 j).im = 0 :=
  fun j hj => ⟨pole_zero_re020 q r hm j hj, pole_zero_im020 q r hm j hj⟩

/-- The same statement phrased on the 015 raw-coordinate index `Fin 24 ⊕ Fin 24`,
which is the form the chart/rate transfer consumes. -/
theorem chart_origin_zero020 (q : Pair084) (r : ℝ) (hm : Mode084 0 q r)
    (j : Fin 24) (hj : j ∈ Zset020) :
    KWBounds015.chart015 q r (Sum.inl j) 0 = 0 ∧
    KWBounds015.chart015 q r (Sum.inr j) 0 = 0 :=
  ⟨by rw [chart_origin_re019]; exact pole_zero_re020 q r hm j hj,
   by rw [chart_origin_im019]; exact pole_zero_im020 q r hm j hj⟩

#print axioms pole_zeros020
#print axioms pole_zeros_all_r020
#print axioms chart_origin_zero020
#print axioms Jsq_row020

end KWPoleRates020

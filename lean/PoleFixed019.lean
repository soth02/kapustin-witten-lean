/-
Branch zero-passage-chart-repair-019 — module 2 (the pole fixed-space law).

The chart origin of module 1 is a FIXED POINT of the rotation about the height
axis, so the literal pole value `X070 ... northPole019` must be fixed by the
whole actual winding-zero fibre action `Xi084 0 θ`, for EVERY angle θ.

At `m = 0` the scalar winding phase is trivial, but the frame rotation `Uc066 θ`
still acts: that is precisely why a zero scalar winding still constrains the pole
value.  This is the fixed-space premise from which the `Z` pole coordinates must
vanish; no rate, integrability, decomposition or sign premise is used here, and
the vanishing of `Z` itself is NOT claimed by this module.
-/
import TraceRate019

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWPassage019

open KWInteger084 KWActual070

/-! ### The north pole is rotation-fixed and admissible for the mode law. -/

/-- Rotation about the height axis fixes the north pole. -/
theorem rot_northPole019 (θ : ℝ) : rot070 θ northPole019 = northPole019 := by
  funext i
  fin_cases i <;> simp [rot070, northPole019]

/-- The north pole is a unit direction. -/
theorem northPole_unit019 : (∑ i, northPole019 i ^ 2) = 1 := by
  simp [northPole019, Fin.sum_univ_three]

/-- The north pole lies in the open upper hemisphere required by `Mode084`. -/
theorem northPole_pos019 : 0 < northPole019 2 := by
  have h : northPole019 2 = 1 := rfl
  rw [h]
  norm_num

/-! ### THE POLE FIXED-SPACE LAW. -/

/-- **Pole fixed-space law.**  Under the actual all-angle winding-zero mode law,
the literal pole value is a fixed point of the full fibre action `Xi084 0 θ` at
EVERY angle `θ`.  The pole is admitted by `Mode084` (it is an upper unit
direction), and it is exactly the direction the rotation fixes. -/
theorem pole_fixed019 (q : Pair084) (r : ℝ) (hm : Mode084 0 q r) (θ : ℝ) :
    Xi084 0 θ (X070 q.1 q.2 r northPole019) = X070 q.1 q.2 r northPole019 := by
  have h := hm northPole019 northPole_unit019 northPole_pos019 θ
  rw [rot_northPole019] at h
  exact h.symm

/-- The same law with the trivial winding-zero scalar phase displayed: the frame
rotation `Uc066 θ` is what still constrains the pole value at `m = 0`. -/
theorem pole_frame_fixed019 (q : Pair084) (r : ℝ) (hm : Mode084 0 q r) (θ : ℝ)
    (i : Fin 24) :
    KWPole066.Uc066 θ (X070 q.1 q.2 r northPole019) i * KWPole066.Phase066 0
      = X070 q.1 q.2 r northPole019 i := by
  simpa [Xi084] using congrFun (pole_fixed019 q r hm θ) i

#print axioms pole_fixed019
#print axioms pole_frame_fixed019

end KWPassage019

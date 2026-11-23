/- Packet 100, lane B -- the ACTUAL physical coupling block `S096` is ANTISYMMETRIC.

This is a transpose property of `S` alone.  Nothing here says the coupling
vanishes: lane B's own witness module `WitnessB100` compiles the nonzero value
`S096 h 0 21 = -2/(1-h^2)` at every interior height.

Route: the accepted 098 correspondence `KWSAll098.S096_eq_Stab097098` identifies
the actual block with the frozen 097 sparse table on `0 < h < 1`, and the frozen
table is exactly antisymmetric as a rational function of `(h, s)` -- proved
entry by entry in `SkewRows100`.  Hypotheses are only `0 < h` and `h < 1`. -/
import SAll098
import SkewRows100

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSkew100

open Finset KWPhysK2096 KWSparse097

/-- The frozen sparse table is antisymmetric, for every index pair. -/
theorem Stab097_skew100 (h : ℝ) (i j : Fin 24) :
    Stab097 h i j = - Stab097 h j i := by
  fin_cases i
  · exact KWSkewRows100.skew_row0 h j
  · exact KWSkewRows100.skew_row1 h j
  · exact KWSkewRows100.skew_row2 h j
  · exact KWSkewRows100.skew_row3 h j
  · exact KWSkewRows100.skew_row4 h j
  · exact KWSkewRows100.skew_row5 h j
  · exact KWSkewRows100.skew_row6 h j
  · exact KWSkewRows100.skew_row7 h j
  · exact KWSkewRows100.skew_row8 h j
  · exact KWSkewRows100.skew_row9 h j
  · exact KWSkewRows100.skew_row10 h j
  · exact KWSkewRows100.skew_row11 h j
  · exact KWSkewRows100.skew_row12 h j
  · exact KWSkewRows100.skew_row13 h j
  · exact KWSkewRows100.skew_row14 h j
  · exact KWSkewRows100.skew_row15 h j
  · exact KWSkewRows100.skew_row16 h j
  · exact KWSkewRows100.skew_row17 h j
  · exact KWSkewRows100.skew_row18 h j
  · exact KWSkewRows100.skew_row19 h j
  · exact KWSkewRows100.skew_row20 h j
  · exact KWSkewRows100.skew_row21 h j
  · exact KWSkewRows100.skew_row22 h j
  · exact KWSkewRows100.skew_row23 h j

/-- **(B1)** The ACTUAL coupling block is antisymmetric on the open height range. -/
theorem S096_skew100 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    KWPhysK2096.S096 h i j = - KWPhysK2096.S096 h j i := by
  rw [KWSAll098.S096_eq_Stab097098 h0 h1 i j, KWSAll098.S096_eq_Stab097098 h0 h1 j i]
  exact Stab097_skew100 h i j

/-- **(B2)** The bilinear form built from the ACTUAL coupling block changes sign
when its two argument vectors are exchanged. -/
theorem sum_swap100 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (u v : Fin 24 → ℝ) :
    (∑ i : Fin 24, ∑ j : Fin 24, u i * KWPhysK2096.S096 h i j * v j)
      = - ∑ i : Fin 24, ∑ j : Fin 24, v i * KWPhysK2096.S096 h i j * u j := by
  have hneg : ∀ f : Fin 24 → ℝ, (∑ i : Fin 24, -(f i)) = - ∑ i : Fin 24, f i := by
    intro f; simp
  calc (∑ i : Fin 24, ∑ j : Fin 24, u i * KWPhysK2096.S096 h i j * v j)
      = ∑ i : Fin 24, ∑ j : Fin 24, -(v j * KWPhysK2096.S096 h j i * u i) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
          rw [S096_skew100 h0 h1 i j]; ring))
    _ = ∑ i : Fin 24, -(∑ j : Fin 24, v j * KWPhysK2096.S096 h j i * u i) :=
        Finset.sum_congr rfl
          (fun i _ => hneg (fun j => v j * KWPhysK2096.S096 h j i * u i))
    _ = -(∑ i : Fin 24, ∑ j : Fin 24, v j * KWPhysK2096.S096 h j i * u i) :=
        hneg (fun i => ∑ j : Fin 24, v j * KWPhysK2096.S096 h j i * u i)
    _ = -(∑ j : Fin 24, ∑ i : Fin 24, v j * KWPhysK2096.S096 h j i * u i) :=
        congrArg Neg.neg Finset.sum_comm
    _ = - ∑ i : Fin 24, ∑ j : Fin 24, v i * KWPhysK2096.S096 h i j * u j := rfl

end KWSkew100

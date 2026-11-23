/-
Packet 063 (parent): the six larger block signs feed the accepted conditional assembly
`KWMatrix062.residual_nonneg_of_six_larger_signs062`; no sign, certificate, support or
invertibility premise remains.  Interior heights `0 < h < 1`, arbitrary original `x : Fin 48 → ℝ`.
-/
import SignsFour063
import SignsSixFirst063
import SignsSixSecond063

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWResidual063

open KWMatrix062 KWCompact061 KWDensity055 KWDensity057 KWProjector054 KWPicone053

/-- The six larger block signs, blocks 0-3 (six-dimensional). -/
theorem six_signs063 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 14, (b : ℕ) < 4 → ∀ y : Fin 48 → ℝ, 0 ≤ residualForm061 h (toOriginal062 (mask062 b y)) :=
  fin14_forall063 (P := fun b => (b : ℕ) < 4 → ∀ y : Fin 48 → ℝ, 0 ≤ residualForm061 h (toOriginal062 (mask062 b y)))
    (fun _ => larger_block_nonneg063_0 h h0 h1)
    (fun _ => larger_block_nonneg063_1 h h0 h1)
    (fun _ => larger_block_nonneg063_2 h h0 h1)
    (fun _ => larger_block_nonneg063_3 h h0 h1)
    (fun hb => absurd hb (by decide)) (fun hb => absurd hb (by decide)) (fun hb => absurd hb (by decide))
    (fun hb => absurd hb (by decide)) (fun hb => absurd hb (by decide)) (fun hb => absurd hb (by decide))
    (fun hb => absurd hb (by decide)) (fun hb => absurd hb (by decide)) (fun hb => absurd hb (by decide))
    (fun hb => absurd hb (by decide))

/-- The two four-dimensional block signs, blocks 4 and 5. -/
theorem four_signs063 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 14, 4 ≤ (b : ℕ) → (b : ℕ) < 6 → ∀ y : Fin 48 → ℝ, 0 ≤ residualForm061 h (toOriginal062 (mask062 b y)) :=
  fin14_forall063 (P := fun b => 4 ≤ (b : ℕ) → (b : ℕ) < 6 → ∀ y : Fin 48 → ℝ, 0 ≤ residualForm061 h (toOriginal062 (mask062 b y)))
    (fun hb _ => absurd hb (by decide)) (fun hb _ => absurd hb (by decide))
    (fun hb _ => absurd hb (by decide)) (fun hb _ => absurd hb (by decide))
    (fun _ _ => larger_block_nonneg063_4 h h0 h1)
    (fun _ _ => larger_block_nonneg063_5 h h0 h1)
    (fun _ hb => absurd hb (by decide)) (fun _ hb => absurd hb (by decide)) (fun _ hb => absurd hb (by decide))
    (fun _ hb => absurd hb (by decide)) (fun _ hb => absurd hb (by decide)) (fun _ hb => absurd hb (by decide))
    (fun _ hb => absurd hb (by decide)) (fun _ hb => absurd hb (by decide))

/-- PRIMARY TARGET (plan 063): the accepted residual expression is nonnegative for every
original vector at every interior height. -/
theorem residual_nonneg063 (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (x : Fin 48 → ℝ) : 0 ≤ KWCompact061.residualForm061 h x :=
  KWMatrix062.residual_nonneg_of_six_larger_signs062 h h0 h1 (six_signs063 h h0 h1) (four_signs063 h h0 h1) x

end KWResidual063

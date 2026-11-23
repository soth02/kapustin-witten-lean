import Block362
import HremLocal363
import Split310
/-! Job 382 first test (card (a)): the 339 HalfAt(Brem) body quoted by 362 (`hBrem` binder of
`KWL0Block362.block_of_leaves`, Block362.lean:31-32, and fifth conjunct of `Leaves362`, Block362.lean:45-46) IS
`KWHremLocal363.HremLocal` (HremLocal363.lean:24) at `Lm := KWL0321.PhysLm0 k`, `rho := KWSplit310.remCut cut`.
Checked by `rfl`; no binder differs. -/
noncomputable section
open Set

namespace KWHordJoin382
open KWTargetPerturbation KWMW268 KWL0321

/-- (a) 362's quoted body = 363's owned name (definitional, `rfl`). -/
theorem hbrem362_eq_hremLocal (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint) (Ω : ℕ → Set Point)
    (N k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (cut : ℕ → Point → ℝ) :
    (∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      KWFinal233.HalfAt (-1 + nu/2) Ω N (KWHalfB303.Brem k (PhysLm0 k) Gm χ (KWSplit310.remCut cut))) =
    KWHremLocal363.HremLocal k (PhysLm0 k) Gm nu Qstar Ω N (KWSplit310.remCut cut) := rfl

/-- (a') The same at the 363 built cutoff: with `cut n p := g (c n p)`, 362's `remCut cut` is 363's `remCut g c`. -/
theorem hbrem362_eq_hremLocal_built (nu : ℝ) (Qstar : Set KWTargetApproximation.BoundaryPoint)
    (Ω : ℕ → Set Point) (N k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (g : ℝ → ℝ) (c : ℕ → Point → ℝ) :
    (∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      KWFinal233.HalfAt (-1 + nu/2) Ω N
        (KWHalfB303.Brem k (PhysLm0 k) Gm χ (KWSplit310.remCut (fun n p => g (c n p))))) =
    KWHremLocal363.HremLocal k (PhysLm0 k) Gm nu Qstar Ω N (KWHremLocal363.remCut g c) := rfl

/-- (a'') The fifth conjunct of `Leaves362` is `HremLocal` (projection through the identity). -/
theorem hremLocal_of_Leaves362 {nu : ℝ} {Qstar : Set KWTargetApproximation.BoundaryPoint} {Ω : ℕ → Set Point}
    {N k : ℕ} {Gm : MSource k →ₗ[ℝ] MState k} {cut : ℕ → Point → ℝ}
    (h : KWL0Block362.Leaves362 nu Qstar Ω N k Gm cut) :
    KWHremLocal363.HremLocal k (PhysLm0 k) Gm nu Qstar Ω N (KWSplit310.remCut cut) :=
  h.2.2.2.2

end KWHordJoin382

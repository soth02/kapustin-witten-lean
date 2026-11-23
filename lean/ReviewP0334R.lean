import Bind309

/-! Reviewer bridge attempt for R-CONV (reviewer-owned): the 060 `normalize` is the inverse of the 015 signed
permutation `p₀` (OutputNormalization.lean:96-104), under the slot reindex a0..a3,b0..b3 ↦ positions 0..7.
If this compiles, R-CONV is a known cross-convention seam already present in the accepted 015 corpus
(`origOutput_eq_p0Map_physOperator`), not a new object. -/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S10C2Review334

open KWAngularOperator KWAlignedAugmentedSource

/-- Position of form slot (s, i) in the normalized eight-row order a0 a1 a2 a3 b0 b1 b2 b3. -/
noncomputable def slotPos : Fin 2 → Fin 4 → Fin 8 := ![![0, 1, 2, 3], ![4, 5, 6, 7]]

/-- Reindex of a normalized `Value` into the 015 slot carrier. -/
noncomputable def asValueVec (x : Value) : EuclideanSpace ℝ (Fin 2 × Fin 4 × Fin 3) :=
  (WithLp.equiv 2 _).symm (fun q : Fin 2 × Fin 4 × Fin 3 => x (slotPos q.1 q.2.1) q.2.2)

theorem asValueVec_apply (x : Value) (q : Fin 2 × Fin 4 × Fin 3) :
    asValueVec x q = x (slotPos q.1 q.2.1) q.2.2 := rfl

/-- **`p₀ ∘ normalize = id` on rows**: the 015 signed permutation undoes the 060 normalization. -/
theorem p0Map_normalize (r : Value) (ρ : Fin 8) (k : Fin 3) :
    p0Map (asValueVec (KWA3StaticTimeSplit.normalize r)) (ρ, k) = r ρ k := by
  fin_cases ρ <;>
    simp [p0Map_apply, asValueVec_apply, slotPos, p0Sign, p0Slot, KWA3StaticTimeSplit.normalize]

end KWEnergyStepC3S10C2Review334

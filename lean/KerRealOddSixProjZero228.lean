import KerRealOddSixRawRows205

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealOddSixProjZero228
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore

/-! Planner unit kernel/230/KC-proj (card KERNEL-P-KC-CARD-PROJECTION-STEP-DEFINITIONS-ONLY-Lean).
Definitions-only pointwise step: the six rotated odd-six coefficients `co 4 0..5 f z` (packaged as
`oddB`, `oddC`, `oddK`, KerRealJoinObjects796.lean:41-43) vanish, hence the sector-4 projection
`proj 4 f z` (796:30-32) vanishes. No analytic premise is used or needed. -/

/-- `pair x y = 0` forces both coordinates to vanish (796:37 `pair`). -/
theorem pair_eq_zero_iff228 (x y : ℝ) : pair x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun p : PairValue => p 0) h
    have h1 := congrArg (fun p : PairValue => p 1) h
    simp [pair] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    ext i
    fin_cases i <;> simp [pair]

/-- The literal six-element sector-4 list (796:28-29; `(4 : Fin 5).val = 4` takes the last branch). -/
theorem sectorBasis_four228 :
    sectorBasis 4 = [b 1 0, b 2 0, rt (a 1 1) (a 2 2), rt (a 1 2) (-a 2 1),
      rt (b 0 1) (a 3 2), rt (b 0 2) (-a 3 1)] := rfl

theorem proj4_zero_of_odd228 (f : Field) (z : SpatialPoint)
    (hB : oddB f z = 0) (hC : oddC f z = 0) (hK : oddK f z = 0) :
    proj 4 f z = 0 := by
  obtain ⟨h0, h1⟩ := (pair_eq_zero_iff228 _ _).1 hB
  obtain ⟨h2, h3⟩ := (pair_eq_zero_iff228 _ _).1 hC
  obtain ⟨h4, h5⟩ := (pair_eq_zero_iff228 _ _).1 hK
  -- `co 4 k f z` is definitionally the inner product with the k-th listed vector (796:33-34).
  have i0 : @inner ℝ FieldValue _ (f z) (b 1 0) = 0 := h0
  have i1 : @inner ℝ FieldValue _ (f z) (b 2 0) = 0 := h1
  have i2 : @inner ℝ FieldValue _ (f z) (rt (a 1 1) (a 2 2)) = 0 := h2
  have i3 : @inner ℝ FieldValue _ (f z) (rt (a 1 2) (-a 2 1)) = 0 := h3
  have i4 : @inner ℝ FieldValue _ (f z) (rt (b 0 1) (a 3 2)) = 0 := h4
  have i5 : @inner ℝ FieldValue _ (f z) (rt (b 0 2) (-a 3 1)) = 0 := h5
  show projValue 4 (f z) = 0
  rw [projValue, sectorBasis_four228]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    i0, i1, i2, i3, i4, i5, zero_smul, add_zero]

end KerRealOddSixProjZero228

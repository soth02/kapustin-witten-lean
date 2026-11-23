import Fred371

/-! Index of the identity on an arbitrary normed space is 0 (no finite-dimensionality). -/

namespace KWFred371

theorem fredIndex_id {K : Type*} [NontriviallyNormedField K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace K E] : fredIndex (ContinuousLinearMap.id K E) = 0 := by
  unfold fredIndex
  rw [ker_id_eq_bot, range_id_eq_top, finrank_bot]
  haveI : Subsingleton (E ⧸ (⊤ : Submodule K E)) := Submodule.subsingleton_quotient_iff_eq_top.2 rfl
  rw [Module.finrank_zero_of_subsingleton]
  simp

end KWFred371

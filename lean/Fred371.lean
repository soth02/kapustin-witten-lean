import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Job mw-fredholm-pred-lean-371: a Fredholm predicate at the pinned Mathlib (v4.19.0)

`IsFredholmAtPin T` : finite-dimensional kernel, closed range, finite-dimensional cokernel
`F / range T`; `fredIndex T = finrank (ker T) - finrank (F / range T)` as an integer.
-/

namespace KWFred371

section General
variable {K : Type*} [NontriviallyNormedField K]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F]

/-- MISS-FRED at the pin: finite-dimensional kernel, closed range, finite-dimensional cokernel. -/
structure IsFredholmAtPin (T : E →L[K] F) : Prop where
  ker_fd : FiniteDimensional K (LinearMap.ker T)
  range_closed : IsClosed (LinearMap.range T : Set F)
  coker_fd : FiniteDimensional K (F ⧸ LinearMap.range T)

/-- The Fredholm index `dim ker T - dim (F / range T)` (an integer). -/
noncomputable def fredIndex (T : E →L[K] F) : ℤ :=
  (Module.finrank K (LinearMap.ker T) : ℤ) - (Module.finrank K (F ⧸ LinearMap.range T) : ℤ)

theorem ker_id_eq_bot : LinearMap.ker (ContinuousLinearMap.id K E) = ⊥ :=
  LinearMap.ker_eq_bot'.2 (fun _ h => h)

theorem range_id_eq_top : LinearMap.range (ContinuousLinearMap.id K E) = ⊤ :=
  LinearMap.range_eq_top.2 (fun x => ⟨x, rfl⟩)

/-- The identity on an ARBITRARY normed space is Fredholm (no finite-dimensionality). -/
theorem isFredholmAtPin_id : IsFredholmAtPin (ContinuousLinearMap.id K E) where
  ker_fd := by rw [ker_id_eq_bot]; infer_instance
  range_closed := by rw [range_id_eq_top]; exact isClosed_univ
  coker_fd := by
    rw [range_id_eq_top]
    haveI : Subsingleton (E ⧸ (⊤ : Submodule K E)) := Submodule.subsingleton_quotient_iff_eq_top.2 rfl
    exact Module.Finite.of_finite

end General
end KWFred371

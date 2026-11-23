import Fib205
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# STATIC-SZA-D6-Lean (job static-sza-d6-lean-225)

dag-hg D6 (dag-hg.json:365-376): `N ∪ {0}` is Lebesgue-null, so `fhat = 0` almost everywhere.
Off `N ∪ {0}` the accepted `KWFib205.fib_step` (review 205) forces `fhat ξ = 0`; the null set
`N ∪ {0}` comes from `hN` and Mathlib's `Real.volume_singleton` (the ZERO leaf).

The concrete operators and the written inputs enter only as hypotheses: `hTH`, `hT`, `hSA`, `hdom`
(183:28, forwarded unchanged to `fib_step`), `hN` and `hx` (197:23 FOU, one null set `N`).
-/

namespace KWSza225

open scoped LinearPMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- dag-hg D6: an eigen-relation `T† x = (I ξ) x` with `x = fhat ξ` for every `ξ` off a null set `N`
gives `fhat = 0` almost everywhere. -/
theorem d6_ae_zero {T H : E →ₗ.[ℂ] E} (hTH : T ≤ H) (hT : Dense (T.domain : Set E))
    (hSA : IsSelfAdjoint H) (hdom : H.domain = T†.domain)
    (fhat : ℝ → E) (N : Set ℝ) (hN : MeasureTheory.volume N = 0)
    (hx : ∀ ξ : ℝ, ξ ∉ N → ∃ x : T†.domain, (x : E) = fhat ξ ∧
      T† x = (Complex.I * (ξ : ℂ)) • (x : E)) :
    fhat =ᵐ[MeasureTheory.volume] 0 := by
  have hnull : MeasureTheory.volume (N ∪ {0}) = 0 :=
    MeasureTheory.measure_union_null hN Real.volume_singleton
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null ?_ hnull
  intro ξ hξ
  simp only [Set.mem_setOf_eq, Pi.zero_apply] at hξ
  by_contra h
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at h
  obtain ⟨x, hxf, hxe⟩ := hx ξ h.1
  exact hξ (by rw [← hxf]; exact KWFib205.fib_step hTH hT hSA hdom ξ h.2 x hxe)

end KWSza225

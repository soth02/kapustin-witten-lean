import D7251

/-! Reviewer controls for job static-sza-d7-lean-251 (review-owned; not producer code).
* R1: the D7 step needs only an EXISTENTIAL seam (some kernel-clause U represents fhat f); then
  `hplan` is not used at all. So the producer's ∀-U seam is a strictly stronger hypothesis whose
  discharge carries 244 S5 uniqueness.
* R1b: ∀-seam + hplan ⇒ ∃-seam (so R1 applies to every datum where the producer's theorem applies).
-/

set_option autoImplicit false

noncomputable section

namespace KWRehome267

open scoped LinearPMap

theorem r1_sza_core_exists_seam {F : Type*} [Zero F] (orth : F → Prop)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] {T H : E →ₗ.[ℂ] E} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set E)) (hSA : IsSelfAdjoint H) (hdom : H.domain = T†.domain)
    (rep : F → MeasureTheory.Lp E 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (fhat : F → ℝ → E) (N : F → Set ℝ)
    (hN : ∀ f, orth f → MeasureTheory.volume (N f) = 0)
    (hx : ∀ f, orth f → ∀ ξ : ℝ, ξ ∉ N f → ∃ x : T†.domain, (x : E) = fhat f ξ ∧
      T† x = (Complex.I * (ξ : ℂ)) • (x : E))
    (hseamE : ∀ f, orth f → ∃ U, KWSzaD7251.PlanVVKernel E U ∧
      fhat f =ᵐ[MeasureTheory.volume] (U (rep f) : ℝ → E))
    (htail : ∀ f, orth f → rep f = 0 → f = 0) :
    ∀ f, orth f → f = 0 := fun f hf => by
  obtain ⟨U, _, hU⟩ := hseamE f hf
  exact htail f hf (KWSzaD7251.d7_core U (rep f) (fhat f) hU
    (KWSza225.d6_ae_zero hTH hT hSA hdom (fhat f) (N f) (hN f hf) (hx f hf)))

theorem r1b_forall_seam_gives_exists {F : Type*} (orth : F → Prop)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (hplan : KWSzaD7251.PlanVV E)
    (rep : F → MeasureTheory.Lp E 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (fhat : F → ℝ → E)
    (hseam : ∀ f, orth f → ∀ U, KWSzaD7251.PlanVVKernel E U →
      fhat f =ᵐ[MeasureTheory.volume] (U (rep f) : ℝ → E)) :
    ∀ f, orth f → ∃ U, KWSzaD7251.PlanVVKernel E U ∧
      fhat f =ᵐ[MeasureTheory.volume] (U (rep f) : ℝ → E) := fun f hf => by
  obtain ⟨U, hU⟩ := hplan
  exact ⟨U, hU, hseam f hf U hU⟩

end KWRehome267

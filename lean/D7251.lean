import A3ConditionalMinimumTarget
import D6225

/-!
# STATIC-SZA-D7-Lean (job static-sza-d7-lean-251)

dag-hg D7 (dag-hg.json:377-378): "Plancherel is injective, so J f = 0, hence f = 0:
StaticZeroAnnihilator d hs.1."

* `PlanVV` is 241 STATEMENT.md:25-33 verbatim (a hypothesis, never an axiom).
* `d7_core`: a linear isometric equivalence `U` on `L²(ℝ;K)`, the seam `fhat =ᵐ U g` and the
  D6 output `fhat =ᵐ 0` give the class equality `U g = 0` (`Lp.ext`), hence `g = 0` (`U.injective`).
* `d7_of_planVV`: the 241 consumer shape (:35-37), with `hplan : PlanVV E`, the 225 residuals
  `hTH hT hSA hdom hN hx` forwarded unchanged to `KWSza225.d6_ae_zero`, and the 225:33 seam.
* `sza_of_d7`: `StaticZeroAnnihilator d hs.1` from the above, per orthogonal `f`, plus ONE further
  named hypothesis `htail` (241 T5-T7 tail: `Πᵀ J f + i0 = 0 → f = 0`), since `J`, `Πᵀ` and
  the identification `E = L²(X;ℂ²⁴)` are not Lean objects.
-/

set_option autoImplicit false

noncomputable section

namespace KWSzaD7251

open scoped LinearPMap

/-- PLAN-VV (241 STATEMENT.md:25-33, verbatim). -/
def PlanVV (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] : Prop :=
  ∃ U : MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) ≃ₗᵢ[ℂ]
        MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ),
    ∀ g : MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ),
      MeasureTheory.Integrable (g : ℝ → K) →
      (U g : ℝ → K) =ᵐ[MeasureTheory.volume] fun ξ : ℝ =>
        (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
          ∫ t : ℝ, Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))) • (g : ℝ → K) t

/-- The kernel clause of `PlanVV` for a given `U` (the body of the existential, verbatim). -/
def PlanVVKernel (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    (U : MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) ≃ₗᵢ[ℂ]
        MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) : Prop :=
  ∀ g : MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ),
      MeasureTheory.Integrable (g : ℝ → K) →
      (U g : ℝ → K) =ᵐ[MeasureTheory.volume] fun ξ : ℝ =>
        (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
          ∫ t : ℝ, Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))) • (g : ℝ → K) t

theorem planVV_iff (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] : PlanVV K ↔ ∃ U, PlanVVKernel K U := Iff.rfl

/-- D7 core: the D6 a.e. zero plus the seam give the Lp class equality `U g = 0`, hence `g = 0`. -/
theorem d7_core {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) ≃ₗᵢ[ℂ]
        MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (g : MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (fhat : ℝ → K) (hseam : fhat =ᵐ[MeasureTheory.volume] (U g : ℝ → K))
    (h6 : fhat =ᵐ[MeasureTheory.volume] 0) : g = 0 := by
  have hU : U g = 0 := by
    apply MeasureTheory.Lp.ext
    exact hseam.symm.trans (h6.trans
      (MeasureTheory.Lp.coeFn_zero (E := K) (p := 2) (μ := MeasureTheory.volume)).symm)
  exact U.injective (hU.trans (map_zero U).symm)

/-- D7 (241 STATEMENT.md:35-37 consumer shape) with `hplan`, the 225 residuals and the 225:33 seam. -/
theorem d7_of_planVV {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] {T H : E →ₗ.[ℂ] E} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set E)) (hSA : IsSelfAdjoint H) (hdom : H.domain = T†.domain)
    (hplan : PlanVV E)
    (g : MeasureTheory.Lp E 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (fhat : ℝ → E) (N : Set ℝ) (hN : MeasureTheory.volume N = 0)
    (hx : ∀ ξ : ℝ, ξ ∉ N → ∃ x : T†.domain, (x : E) = fhat ξ ∧
      T† x = (Complex.I * (ξ : ℂ)) • (x : E))
    (hseam : ∀ U, PlanVVKernel E U → fhat =ᵐ[MeasureTheory.volume] (U g : ℝ → E)) :
    g = 0 := by
  obtain ⟨U, hU⟩ := hplan
  exact d7_core U g fhat (hseam U hU) (KWSza225.d6_ae_zero hTH hT hSA hdom fhat N hN hx)

/-- Typed layer of the SZA step over an abstract carrier `F` and guard `orth`. -/
theorem sza_core {F : Type*} [Zero F] (orth : F → Prop)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] {T H : E →ₗ.[ℂ] E} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set E)) (hSA : IsSelfAdjoint H) (hdom : H.domain = T†.domain)
    (hplan : PlanVV E)
    (rep : F → MeasureTheory.Lp E 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (fhat : F → ℝ → E) (N : F → Set ℝ)
    (hN : ∀ f, orth f → MeasureTheory.volume (N f) = 0)
    (hx : ∀ f, orth f → ∀ ξ : ℝ, ξ ∉ N f → ∃ x : T†.domain, (x : E) = fhat f ξ ∧
      T† x = (Complex.I * (ξ : ℂ)) • (x : E))
    (hseam : ∀ f, orth f → ∀ U, PlanVVKernel E U →
      fhat f =ᵐ[MeasureTheory.volume] (U (rep f) : ℝ → E))
    (htail : ∀ f, orth f → rep f = 0 → f = 0) :
    ∀ f, orth f → f = 0 := fun f hf =>
  htail f hf (d7_of_planVV hTH hT hSA hdom hplan (rep f) (fhat f) (N f) (hN f hf) (hx f hf)
    (hseam f hf))

/-- The static-core orthogonality guard of `StaticZeroAnnihilator` (A3ConditionalMinimumTarget:22-24). -/
def StaticOrth (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (f : KWA3OutputL2.OutputL2) : Prop :=
  ∀ (u : KWTargetPerturbation.Correction) (hu : KWA2CoreSobolev.Core u),
    (inner f (KWA3StaticCore.staticCoreOutput d hs 0 u hu) : ℝ) = 0

/-- D7 for hannihilator: `StaticZeroAnnihilator d hs.1` from `PlanVV E`, the 225 residuals and the
225:33 seam (per orthogonal `f`), and the one further named hypothesis `htail` (241 T5-T7 tail). -/
theorem sza_of_d7 (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] {T H : E →ₗ.[ℂ] E} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set E)) (hSA : IsSelfAdjoint H) (hdom : H.domain = T†.domain)
    (hplan : PlanVV E)
    (rep : KWA3OutputL2.OutputL2 → MeasureTheory.Lp E 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (fhat : KWA3OutputL2.OutputL2 → ℝ → E) (N : KWA3OutputL2.OutputL2 → Set ℝ)
    (hN : ∀ f, StaticOrth d hs.1 f → MeasureTheory.volume (N f) = 0)
    (hx : ∀ f, StaticOrth d hs.1 f → ∀ ξ : ℝ, ξ ∉ N f → ∃ x : T†.domain, (x : E) = fhat f ξ ∧
      T† x = (Complex.I * (ξ : ℂ)) • (x : E))
    (hseam : ∀ f, StaticOrth d hs.1 f → ∀ U, PlanVVKernel E U →
      fhat f =ᵐ[MeasureTheory.volume] (U (rep f) : ℝ → E))
    (htail : ∀ f, StaticOrth d hs.1 f → rep f = 0 → f = 0) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  sza_core (StaticOrth d hs.1) hTH hT hSA hdom hplan rep fhat N hN hx hseam htail

end KWSzaD7251

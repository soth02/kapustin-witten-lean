/-
Packet 082 lane A.

Smoothness of an oriented interval average in a parameter: if the integrand
`G : ℝ × (Fin 3 → ℝ) → E` is jointly `C^∞` (E any real normed space), then
`fun z => ∫ t in a..b, G (t, z)` is `C^∞`.

The proof is codomain-polymorphic: it differentiates under the integral sign with an
explicit compact domination bound, identifies `fderiv` of the average with the average of
the spatial-slot partial derivative, and then induct over FINITE orders with the codomain
`E` generalised (the induction replaces `E` by `(Fin 3 → ℝ) →L[ℝ] E` at each step).
`SpatialPoint` is reducibly `Fin 3 → ℝ`, so every statement applies to it directly.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

noncomputable section

namespace KWSmooth082

open scoped ContDiff
open MeasureTheory

universe u

/-- The partial derivative of `G` in the spatial slot, as a continuous linear map. -/
noncomputable def slotFDeriv {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ × (Fin 3 → ℝ) → E) (p : ℝ × (Fin 3 → ℝ)) : (Fin 3 → ℝ) →L[ℝ] E :=
  (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ))

/-- The spatial-slot partial derivative of a `C^∞` integrand is again `C^∞`. -/
theorem contDiff_slotFDeriv {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ × (Fin 3 → ℝ) → E) (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (slotFDeriv G) :=
  (hG.fderiv_right (by simp)).clm_comp contDiff_const

/-- `slotFDeriv` is the derivative of the spatial slice. -/
theorem hasFDerivAt_slot {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ × (Fin 3 → ℝ) → E) (hG : ContDiff ℝ ∞ G) (t : ℝ) (z : Fin 3 → ℝ) :
    HasFDerivAt (fun w : Fin 3 → ℝ => G (t, w)) (slotFDeriv G (t, z)) z :=
  (hG.differentiable (by simp)).differentiableAt.hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right t z)

/-- Differentiation under the interval integral, with an explicit compact domination bound. -/
theorem hasFDerivAt_average {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (G : ℝ × (Fin 3 → ℝ) → E) (hG : ContDiff ℝ ∞ G) (z₀ : Fin 3 → ℝ) :
    HasFDerivAt (fun z : Fin 3 → ℝ => ∫ t in a..b, G (t, z))
      (∫ t in a..b, slotFDeriv G (t, z₀)) z₀ := by
  have hGc : Continuous G := hG.continuous
  have hDc : Continuous (slotFDeriv G) := (contDiff_slotFDeriv G hG).continuous
  have hK : IsCompact (Set.uIcc a b ×ˢ Metric.closedBall z₀ 1) :=
    isCompact_uIcc.prod (isCompact_closedBall z₀ 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hDc.continuousOn
  have hmeas : ∀ z : Fin 3 → ℝ,
      AEStronglyMeasurable (fun t : ℝ => G (t, z)) (volume.restrict (Set.uIoc a b)) :=
    fun z => (hGc.comp (Continuous.prodMk_left z)).aestronglyMeasurable
  have hmeasD : AEStronglyMeasurable (fun t : ℝ => slotFDeriv G (t, z₀))
      (volume.restrict (Set.uIoc a b)) :=
    (hDc.comp (Continuous.prodMk_left z₀)).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.uIoc a b)),
      ∀ z ∈ Metric.ball z₀ 1, ‖slotFDeriv G (t, z)‖ ≤ C := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall ?_
    intro t ht z hz
    exact hC (t, z) ⟨Set.uIoc_subset_uIcc ht, Metric.ball_subset_closedBall hz⟩
  have hderiv : ∀ᵐ t ∂(volume.restrict (Set.uIoc a b)),
      ∀ z ∈ Metric.ball z₀ 1,
        HasFDerivAt (fun w : Fin 3 → ℝ => G (t, w)) (slotFDeriv G (t, z)) z :=
    Filter.Eventually.of_forall fun t z _ => hasFDerivAt_slot G hG t z
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun z t => G (t, z)) (F' := fun z t => slotFDeriv G (t, z)) (bound := fun _ => C)
    one_pos (Filter.Eventually.of_forall fun z => hmeas z)
    ((hGc.comp (Continuous.prodMk_left z₀)).intervalIntegrable a b)
    hmeasD hbound intervalIntegrable_const hderiv

/-- Finite-order smoothness of the average, with the codomain generalised. -/
theorem contDiff_average_nat (a b : ℝ) :
    ∀ (n : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (G : ℝ × (Fin 3 → ℝ) → E), ContDiff ℝ ∞ G →
      ContDiff ℝ (n : WithTop ℕ∞) (fun z : Fin 3 → ℝ => ∫ t in a..b, G (t, z)) := by
  intro n
  induction n with
  | zero =>
      intro E _ _ G hG
      have hdiff : Differentiable ℝ (fun z : Fin 3 → ℝ => ∫ t in a..b, G (t, z)) :=
        fun z => (hasFDerivAt_average a b G hG z).differentiableAt
      have h0 : ContDiff ℝ (0 : WithTop ℕ∞) (fun z : Fin 3 → ℝ => ∫ t in a..b, G (t, z)) :=
        contDiff_zero.2 hdiff.continuous
      simpa using h0
  | succ n ih =>
      intro E _ _ G hG
      have hder : ∀ z : Fin 3 → ℝ,
          HasFDerivAt (fun z : Fin 3 → ℝ => ∫ t in a..b, G (t, z))
            (∫ t in a..b, slotFDeriv G (t, z)) z := fun z => hasFDerivAt_average a b G hG z
      have hdiff : Differentiable ℝ (fun z : Fin 3 → ℝ => ∫ t in a..b, G (t, z)) :=
        fun z => (hder z).differentiableAt
      have hfd : fderiv ℝ (fun z : Fin 3 → ℝ => ∫ t in a..b, G (t, z))
          = fun z : Fin 3 → ℝ => ∫ t in a..b, slotFDeriv G (t, z) :=
        funext fun z => (hder z).fderiv
      have hstep : ContDiff ℝ ((n : WithTop ℕ∞) + 1)
          (fun z : Fin 3 → ℝ => ∫ t in a..b, G (t, z)) := by
        refine contDiff_succ_iff_fderiv.2 ⟨hdiff, ?_, ?_⟩
        · intro htop
          exact absurd htop (by simp)
        · rw [hfd]
          exact ih (slotFDeriv G) (contDiff_slotFDeriv G hG)
      simpa using hstep

/-- **Main supplier.**  The `a..b` average of a jointly `C^∞` integrand is `C^∞`. -/
theorem contDiff_average {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (G : ℝ × (Fin 3 → ℝ) → E) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun z : Fin 3 → ℝ => ∫ t in a..b, G (t, z)) :=
  contDiff_infty.2 fun n => contDiff_average_nat a b n G hG

/-- Packet form: the `0..2π` orbit average of a jointly `C^∞` integrand is `C^∞`. -/
theorem contDiff_phiAverage {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : ℝ × (Fin 3 → ℝ) → E) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun z : Fin 3 → ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), G (φ, z)) :=
  contDiff_average 0 (2 * Real.pi) G hG

/-- Curried packet form, the shape the projector consumer uses. -/
theorem contDiff_phiAverage_curried {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : ℝ → (Fin 3 → ℝ) → E)
    (hg : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) => g p.1 p.2)) :
    ContDiff ℝ ∞ (fun z : Fin 3 → ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ z) :=
  contDiff_average 0 (2 * Real.pi) (fun p : ℝ × (Fin 3 → ℝ) => g p.1 p.2) hg

/-- Normalised curried packet form: a real scalar multiple of the orbit average. -/
theorem contDiff_phiAverage_smul {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : ℝ) (g : ℝ → (Fin 3 → ℝ) → E)
    (hg : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) => g p.1 p.2)) :
    ContDiff ℝ ∞ (fun z : Fin 3 → ℝ => c • ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ z) :=
  (c • ContinuousLinearMap.id ℝ E).contDiff.comp (contDiff_phiAverage_curried g hg)

end KWSmooth082

#print axioms KWSmooth082.contDiff_average
#print axioms KWSmooth082.contDiff_phiAverage
#print axioms KWSmooth082.contDiff_phiAverage_curried
#print axioms KWSmooth082.contDiff_phiAverage_smul

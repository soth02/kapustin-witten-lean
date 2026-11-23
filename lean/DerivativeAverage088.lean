/-
Packet 088 lane B.

Differentiation of a WEIGHTED oriented interval average with respect to the SPATIAL
variable.  If `G : ℝ × SpatialPoint → E` is jointly `C^∞` and `w : ℝ → ℝ` is merely
CONTINUOUS (no smoothness of the weight is used or available for `K087 N`), then

  `fun z => ∫ t in a..b, w t • G (t, z)`

is Frechet differentiable at every `z₀` with derivative `∫ t in a..b, w t • D G (t, z₀)`,
where `D = KWSmooth082.slotFDeriv` is the accepted spatial-slot partial derivative.

The proof is the accepted packet-082 skeleton
(`work/auto-kw-angular-082/agents/a/SmoothAverage082.lean`, `hasFDerivAt_average`) with
the weight inserted: differentiation under the integral sign with an explicit compact
domination bound `Cw * C` on `Set.uIcc a b ×ˢ Metric.closedBall z₀ 1`, where `C` bounds
the slot derivative and `Cw` bounds `|w|` on `Set.uIcc a b`.

The specialisation to the Fejer kernel `K087 N` uses only the CONTINUITY clause of the
accepted kernel package `KWKernelFinal087.kernel_package_final087`.  The weight acts by
the REAL scalar action on `E`; `E` is arbitrary, so the physical fibre `Fin 24 → ℂ` with
its DEFAULT Pi (supremum) norm is covered and no Hilbert isometry is used.
-/
import KernelFinal087
import SmoothAverage082

set_option autoImplicit false

noncomputable section

namespace KWDerivAvg088

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084 KWKernel087
open scoped ContDiff
open MeasureTheory

/-- **Weighted differentiation under the interval integral.**  The weight `w` need only be
continuous; the spatial derivative passes under the oriented integral. -/
theorem hasFDerivAt_weighted_average088 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    (G : ℝ × SpatialPoint → E) (hG : ContDiff ℝ ∞ G) (z₀ : SpatialPoint) :
    HasFDerivAt (fun z : SpatialPoint => ∫ t in a..b, w t • G (t, z))
      (∫ t in a..b, w t • KWSmooth082.slotFDeriv G (t, z₀)) z₀ := by
  have hGc : Continuous G := hG.continuous
  have hDc : Continuous (KWSmooth082.slotFDeriv G) :=
    (KWSmooth082.contDiff_slotFDeriv G hG).continuous
  have hK : IsCompact (Set.uIcc a b ×ˢ Metric.closedBall z₀ 1) :=
    isCompact_uIcc.prod (isCompact_closedBall z₀ 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hDc.continuousOn
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, ∀ x ∈ Set.uIcc a b, ‖w x‖ ≤ Cw :=
    (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hw.continuousOn
  have hCw0 : (0 : ℝ) ≤ Cw := le_trans (norm_nonneg (w a)) (hCw a Set.left_mem_uIcc)
  have hmeas : ∀ z : SpatialPoint,
      AEStronglyMeasurable (fun t : ℝ => w t • G (t, z)) (volume.restrict (Set.uIoc a b)) :=
    fun z => (hw.smul (hGc.comp (Continuous.prodMk_left z))).aestronglyMeasurable
  have hmeasD : AEStronglyMeasurable
      (fun t : ℝ => w t • KWSmooth082.slotFDeriv G (t, z₀)) (volume.restrict (Set.uIoc a b)) :=
    (hw.smul (hDc.comp (Continuous.prodMk_left z₀))).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.uIoc a b)),
      ∀ z ∈ Metric.ball z₀ 1, ‖w t • KWSmooth082.slotFDeriv G (t, z)‖ ≤ Cw * C := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall ?_
    intro t ht z hz
    have ht' : t ∈ Set.uIcc a b := Set.uIoc_subset_uIcc ht
    refine le_trans (_root_.norm_smul_le (w t) (KWSmooth082.slotFDeriv G (t, z))) ?_
    exact mul_le_mul (hCw t ht')
      (hC (t, z) ⟨ht', Metric.ball_subset_closedBall hz⟩) (norm_nonneg _) hCw0
  have hderiv : ∀ᵐ t ∂(volume.restrict (Set.uIoc a b)),
      ∀ z ∈ Metric.ball z₀ 1,
        HasFDerivAt (fun y : SpatialPoint => w t • G (t, y))
          (w t • KWSmooth082.slotFDeriv G (t, z)) z :=
    Filter.Eventually.of_forall fun t z _ =>
      (KWSmooth082.hasFDerivAt_slot G hG t z).const_smul (w t)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun z t => w t • G (t, z))
    (F' := fun z t => w t • KWSmooth082.slotFDeriv G (t, z))
    (bound := fun _ => Cw * C)
    one_pos (Filter.Eventually.of_forall fun z => hmeas z)
    ((hw.smul (hGc.comp (Continuous.prodMk_left z₀))).intervalIntegrable a b)
    hmeasD hbound intervalIntegrable_const hderiv

/-- **Packet form.**  The normalised Fejer-kernel orbit average differentiates under the
integral in the spatial variable.  Only continuity of `K087 N` is used. -/
theorem hasFDerivAt_kernelAverage088 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (G : ℝ × SpatialPoint → E) (hG : ContDiff ℝ ∞ G) (z₀ : SpatialPoint) :
    HasFDerivAt
      (fun z : SpatialPoint =>
        ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0:ℝ)..(2 * Real.pi), KWKernel087.K087 N θ • G (θ, z))
      (((2 * Real.pi)⁻¹ : ℝ) •
        ∫ θ in (0:ℝ)..(2 * Real.pi), KWKernel087.K087 N θ • KWSmooth082.slotFDeriv G (θ, z₀)) z₀ :=
  (hasFDerivAt_weighted_average088 0 (2 * Real.pi) (KWKernel087.K087 N)
      (KWKernelFinal087.kernel_package_final087 N).2.1 G hG z₀).const_smul
    ((2 * Real.pi)⁻¹ : ℝ)

/-- The same statement read off as an identity of `fderiv`. -/
theorem fderiv_kernelAverage088 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (G : ℝ × SpatialPoint → E) (hG : ContDiff ℝ ∞ G) (z₀ : SpatialPoint) :
    fderiv ℝ
      (fun z : SpatialPoint =>
        ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0:ℝ)..(2 * Real.pi), KWKernel087.K087 N θ • G (θ, z)) z₀
      = ((2 * Real.pi)⁻¹ : ℝ) •
        ∫ θ in (0:ℝ)..(2 * Real.pi), KWKernel087.K087 N θ • KWSmooth082.slotFDeriv G (θ, z₀) :=
  (hasFDerivAt_kernelAverage088 N G hG z₀).fderiv

end KWDerivAvg088

end

#print axioms KWDerivAvg088.hasFDerivAt_weighted_average088
#print axioms KWDerivAvg088.hasFDerivAt_kernelAverage088
#print axioms KWDerivAvg088.fderiv_kernelAverage088

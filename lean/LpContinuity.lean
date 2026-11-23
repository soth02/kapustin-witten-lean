import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.InnerProductSpace.LinearMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace LpContinuity

variable {X F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] (μ : Measure X)

/-- The operator-norm bounded lift of a fibre map to L². -/
noncomputable def liftLp : (F →L[ℂ] F) →L[ℂ] (Lp F 2 μ →L[ℂ] Lp F 2 μ) :=
  LinearMap.mkContinuous
    { toFun := fun L => L.compLpL 2 μ
      map_add' := fun L M => L.add_compLpL M
      map_smul' := fun c L => L.smul_compLpL c }
    1 (fun L => by simpa using (L.norm_compLpL_le (p := 2) (μ := μ)))

variable [TopologicalSpace X] [BorelSpace X] [R1Space X]
  [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

/-- Strong continuity from an a.e. twisted-pullback representative.
No group law, periodicity, or existence construction is assumed. -/
theorem continuous_of_representative
    (ρ : ℝ → C(X, X)) (hρ : Continuous ρ)
    (hmp : ∀ s, MeasurePreserving (ρ s) μ μ)
    (W : ℝ → F →L[ℂ] F) (hW : Continuous W)
    (U : ℝ → Lp F 2 μ →L[ℂ] Lp F 2 μ)
    (hrep : ∀ s f, (U s f : X → F) =ᵐ[μ] fun x => W s (f (ρ s x)))
    (f : Lp F 2 μ) : Continuous (fun s => U s f) := by
  have hpull : Continuous (fun s => Lp.compMeasurePreserving (ρ s) (hmp s) f) :=
    continuous_const.compMeasurePreservingLp hρ hmp (by simp)
  have hlift : Continuous (fun s => (W s).compLpL 2 μ) :=
    (liftLp (F := F) μ).continuous.comp hW
  have heq : ∀ s, U s f = (W s).compLpL 2 μ
      (Lp.compMeasurePreserving (ρ s) (hmp s) f) := by
    intro s
    apply Lp.ext
    filter_upwards [hrep s f,
      (W s).coeFn_compLpL (Lp.compMeasurePreserving (ρ s) (hmp s) f),
      Lp.coeFn_compMeasurePreserving f (hmp s)] with x hx hy hz
    exact hx.trans (hy.trans (congrArg (W s) hz)).symm
  simpa only [← heq] using hlift.clm_apply hpull

/-- Complex inner products are conjugate-linear in their first argument.
The inverse parameter therefore occurs on the second argument. -/
theorem inner_unit_of_isometric_group
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : ℝ → H →L[ℂ] H)
    (hnorm : ∀ s a, ‖U s a‖ = ‖a‖)
    (hzero : U 0 = ContinuousLinearMap.id ℂ H)
    (hadd : ∀ s t, U (s + t) = (U s).comp (U t))
    (s : ℝ) (a b : H) : ⟪U s a, b⟫_ℂ = ⟪a, U (-s) b⟫_ℂ := by
  have hinv : U s (U (-s) b) = b := by
    have h := congrArg (fun L : H →L[ℂ] H => L b) (hadd s (-s))
    simpa [hzero] using h.symm
  calc
    ⟪U s a, b⟫_ℂ = ⟪U s a, U s (U (-s) b)⟫_ℂ := by rw [hinv]
    _ = ⟪a, U (-s) b⟫_ℂ :=
      (LinearMap.norm_map_iff_inner_map_map (U s)).mp (hnorm s) a (U (-s) b)

end LpContinuity

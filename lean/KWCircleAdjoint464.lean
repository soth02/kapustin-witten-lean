import CircleAction
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace

namespace KWCircleAdjoint464

/-- `D.U s`, packaged as a complex linear isometry of `L²` (norm preservation is
`KWCircle.Datum.norm_U`). -/
noncomputable def Uli {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {μ : Measure X} (D : KWCircle.Datum (F := F) μ) (s : ℝ) :
    Lp F 2 μ →ₗᵢ[ℂ] Lp F 2 μ where
  toLinearMap := (D.U s).toLinearMap
  norm_map' := D.norm_U s

/-- Each `D.U s` preserves the `L²` inner product (polarization, via
`LinearIsometry.inner_map_map`). -/
theorem inner_U_U {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {μ : Measure X} (D : KWCircle.Datum (F := F) μ) (s : ℝ)
    (x y : Lp F 2 μ) : ⟪D.U s x, D.U s y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (Uli D s).inner_map_map x y

/-- `D.U s` undoes `D.U (-s)`. -/
theorem U_U_neg {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {μ : Measure X} (D : KWCircle.Datum (F := F) μ) (s : ℝ)
    (b : Lp F 2 μ) : D.U s (D.U (-s) b) = b := by
  have h := congrArg (fun T : Lp F 2 μ →L[ℂ] Lp F 2 μ => T b) (D.add_U s (-s))
  simp only [add_neg_cancel, D.zero_U, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply] at h
  exact h.symm

theorem circle_U_adjoint {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (μ : Measure X) (D : KWCircle.Datum (F := F) μ)
    (s : ℝ) (a b : Lp F 2 μ) :
    ⟪D.U s a, b⟫_ℂ = ⟪a, D.U (-s) b⟫_ℂ := by
  calc ⟪D.U s a, b⟫_ℂ = ⟪D.U s a, D.U s (D.U (-s) b)⟫_ℂ := by rw [U_U_neg D s b]
    _ = ⟪a, D.U (-s) b⟫_ℂ := inner_U_U D s a (D.U (-s) b)

end KWCircleAdjoint464

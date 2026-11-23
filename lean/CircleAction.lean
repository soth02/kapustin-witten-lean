import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace KWCircle
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℂ F] (μ : Measure X)

/-- No continuity in the time variable is imposed. -/
structure Datum where
  rho : ℝ → X → X
  mp : ∀ s, MeasurePreserving (rho s) μ μ
  rho_zero : ∀ x, rho 0 x = x
  rho_add : ∀ s t x, rho (s + t) x = rho t (rho s x)
  rho_period : ∀ s x, rho (s + 2 * Real.pi) x = rho s x
  W : ℝ → F →L[ℂ] F
  W_norm : ∀ s v, ‖W s v‖ = ‖v‖
  W_zero : W 0 = ContinuousLinearMap.id ℂ F
  W_add : ∀ s t, W (s + t) = (W s).comp (W t)
  W_period : ∀ s, W (s + 2 * Real.pi) = W s

namespace Datum
variable {μ} (D : Datum (F := F) μ)
noncomputable def U (s : ℝ) : Lp F 2 μ →L[ℂ] Lp F 2 μ :=
  ((D.W s).compLpL 2 μ).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (D.rho s) (D.mp s)).toContinuousLinearMap

theorem representative (s : ℝ) (f : Lp F 2 μ) :
    D.U s f =ᵐ[μ] fun x => D.W s (f (D.rho s x)) := by
  have h₁ := (D.W s).coeFn_compLpL
    (Lp.compMeasurePreserving (D.rho s) (D.mp s) f)
  have h₂ := Lp.coeFn_compMeasurePreserving f (D.mp s)
  filter_upwards [h₁, h₂] with x hx hy
  exact hx.trans (congrArg (D.W s) hy)

theorem norm_U (s : ℝ) (f : Lp F 2 μ) : ‖D.U s f‖ = ‖f‖ := by
  let g := Lp.compMeasurePreserving (D.rho s) (D.mp s) f
  have h : D.U s f =ᵐ[μ] fun x => D.W s (g x) :=
    (D.W s).coeFn_compLpL g
  have hn : ∀ᵐ x ∂μ, ‖D.U s f x‖ = ‖g x‖ := by
    filter_upwards [h] with x hx
    rw [hx, D.W_norm]
  calc
    ‖D.U s f‖ = ‖g‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae hn]
    _ = ‖f‖ := Lp.norm_compMeasurePreserving f (D.mp s)

theorem isometry_U (s : ℝ) : Isometry (D.U s) :=
  AddMonoidHomClass.isometry_of_norm (D.U s) (D.norm_U s)

theorem zero_U : D.U 0 = ContinuousLinearMap.id ℂ (Lp F 2 μ) := by
  ext1 f
  apply Lp.ext
  filter_upwards [D.representative 0 f] with x hx
  simpa only [D.rho_zero, D.W_zero, ContinuousLinearMap.id_apply] using hx

theorem add_U (s t : ℝ) : D.U (s + t) = (D.U s).comp (D.U t) := by
  ext1 f
  apply Lp.ext
  have ht := (D.mp s).quasiMeasurePreserving.ae_eq_comp (D.representative t f)
  filter_upwards [D.representative (s + t) f,
    D.representative s (D.U t f), ht] with x hst hs ht
  change (D.U (s + t) f) x = (D.U s (D.U t f)) x
  rw [hst, hs, D.rho_add, D.W_add, ContinuousLinearMap.comp_apply]
  exact congrArg (D.W s) ht.symm

theorem period_U (s : ℝ) : D.U (s + 2 * Real.pi) = D.U s := by
  ext1 f
  apply Lp.ext
  filter_upwards [D.representative (s + 2 * Real.pi) f, D.representative s f] with x h₁ h₂
  rw [D.rho_period, D.W_period] at h₁
  exact h₁.trans h₂.symm

end Datum

noncomputable def identityDatum : Datum (F := F) μ where
  rho _ := id
  mp _ := MeasurePreserving.id μ
  rho_zero _ := rfl
  rho_add _ _ _ := rfl
  rho_period _ _ := rfl
  W _ := ContinuousLinearMap.id ℂ F
  W_norm _ _ := rfl
  W_zero := rfl
  W_add _ _ := rfl
  W_period _ := rfl

theorem datum_inhabited : Nonempty (Datum (F := F) μ) := ⟨identityDatum μ⟩

end KWCircle

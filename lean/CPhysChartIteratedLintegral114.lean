import CPhysData
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace CPhysChartIteratedLintegral114
theorem chart_lintegral_iterated (g : (Fin 3 → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ξ in {ξ : Fin 3 → ℝ | 0 < ξ 1 ∧ ξ 1 < 1 ∧ 0 < ξ 2 ∧ ξ 2 < 2 * Real.pi}, g ξ =
      ∫⁻ t : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1,
        ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), g ![t, h, φ] := by
  let s : Fin 3 → Set ℝ := ![Set.univ, Set.Ioo 0 1, Set.Ioo 0 (2 * Real.pi)]
  let μ : Fin 3 → Measure ℝ := fun i => volume.restrict (s i)
  have hS : {ξ : Fin 3 → ℝ | 0 < ξ 1 ∧ ξ 1 < 1 ∧ 0 < ξ 2 ∧ ξ 2 < 2 * Real.pi} =
      Set.univ.pi s := by
    ext ξ
    simp [Set.mem_pi, s, Fin.forall_fin_succ, and_assoc]
  haveI : ∀ i, SigmaFinite (μ i) := by
    intro i
    fin_cases i <;> dsimp [μ, s] <;> infer_instance
  let e₃ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let ν : Fin 2 → Measure ℝ := fun j => μ ((0 : Fin 3).succAbove j)
  haveI : ∀ j, SigmaFinite (ν j) := fun j => inferInstanceAs (SigmaFinite (μ _))
  let e₂ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have mp₃ : MeasurePreserving e₃ (Measure.pi μ) ((μ 0).prod (Measure.pi ν)) :=
    measurePreserving_piFinSuccAbove μ 0
  have mp₂ : MeasurePreserving e₂ (Measure.pi ν) ((ν 0).prod (ν 1)) :=
    measurePreserving_piFinTwo ν
  rw [hS, volume_pi, Measure.restrict_pi_pi]
  change (∫⁻ ξ, g ξ ∂Measure.pi μ) = _
  rw [← (MeasurePreserving.symm e₃ mp₃).lintegral_comp hg]
  have hm₃ : Measurable (fun z : ℝ × (Fin 2 → ℝ) => g (e₃.symm z)) :=
    hg.comp e₃.symm.measurable
  rw [lintegral_prod (fun z => g (e₃.symm z)) hm₃.aemeasurable]
  have hμ₀ : μ 0 = volume := by simp [μ, s]
  rw [hμ₀]
  apply lintegral_congr
  intro t
  have hm : Measurable (fun f : Fin 2 → ℝ => g (e₃.symm (t, f))) :=
    hg.comp (e₃.symm.measurable.comp (measurable_const.prodMk measurable_id))
  rw [← (MeasurePreserving.symm e₂ mp₂).lintegral_comp hm]
  have hm₂ : Measurable (fun z : ℝ × ℝ => g (e₃.symm (t, e₂.symm z))) :=
    hm.comp e₂.symm.measurable
  rw [lintegral_prod (fun z => g (e₃.symm (t, e₂.symm z))) hm₂.aemeasurable]
  have hν₀ : ν 0 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by simp [ν, μ, s]
  have hν₁ : ν 1 = volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by simp [ν, μ, s]
  rw [hν₀, hν₁]
  apply lintegral_congr
  intro h
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc :
    Set.Ioo (0 : ℝ) (2 * Real.pi) =ᵐ[volume] Set.Ioc (0 : ℝ) (2 * Real.pi))]
  apply lintegral_congr
  intro φ
  congr 1
  ext i
  fin_cases i <;> simp [e₃, e₂, MeasurableEquiv.piFinSuccAbove,
    MeasurableEquiv.piFinTwo, Fin.insertNthEquiv, Fin.insertNth_zero]
  rfl
end CPhysChartIteratedLintegral114

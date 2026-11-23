import CubeOrthogonality1160
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set CubeOrthogonality1160
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3CubeHaar
abbrev R3 := Fin 3 → ℝ

theorem unit_cover_preserves :
    MeasurePreserving (fun (x : R3) (j : Fin 3) => (x j : UnitAddCircle))
      (volume.restrict (Q (1/2))) (Measure.pi (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle))) := by
  have hm : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Ioo (-(1/2) : ℝ) (1/2))) (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
    have h := UnitAddCircle.measurePreserving_mk (-(1/2) : ℝ)
    have he : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      simp
    rw [he] at h
    rw [restrict_Ioo_eq_restrict_Ioc]
    convert h using 1
    norm_num
  have result := measurePreserving_pi (ι := Fin 3) (fun _ => volume.restrict (Ioo (-(1/2) : ℝ) (1/2)))
    (fun _ => (AddCircle.haarAddCircle : Measure UnitAddCircle)) (fun _ => hm)
  rw [Q_eq]
  change MeasurePreserving _ ((Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict _) _
  rw [Measure.restrict_pi_pi]
  exact result

theorem scaled_cube_integral (f : R3 → ℂ) :
    (∫ x in Q (1/2), f ((6 : ℝ) • x)) = (1/216 : ℂ) * ∫ r in Q 3, f r := by
  have hmem (x : R3) : (6 : ℝ) • x ∈ Q 3 ↔ x ∈ Q (1/2) := by
    constructor <;> intro h j <;> obtain ⟨h1,h2⟩ := h j <;>
      simp only [Pi.smul_apply, smul_eq_mul] at * <;> constructor <;> linarith
  have hind (x : R3) : (Q 3).indicator f ((6 : ℝ) • x) =
      (Q (1/2)).indicator (fun x => f ((6 : ℝ) • x)) x := by
    classical
    by_cases hx : x ∈ Q (1/2)
    · rw [indicator_of_mem ((hmem x).mpr hx), indicator_of_mem hx]
    · rw [indicator_of_not_mem (mt (hmem x).mp hx), indicator_of_not_mem hx]
  have H := MeasureTheory.Measure.integral_comp_smul_of_nonneg (volume : Measure R3)
    ((Q 3).indicator f) 6 (hR := by norm_num)
  simp only [hind, integral_indicator (measurableSet_Q _), Complex.real_smul] at H
  norm_num [Module.finrank_pi_fintype] at H ⊢
  exact H

end Input3CubeHaar

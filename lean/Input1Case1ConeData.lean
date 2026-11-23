import Input1Case1Source
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1UpperGraphGeometry1547
open Input1Case1Current Input1Case1Source Input1StepBSectors
open scoped ContDiff
namespace Input1Case1ConeData

theorem current_smooth : ContDiff ℝ ∞ (fun w : ℂ × ℂ => current w.1 w.2) := by
  apply contDiff_euclidean.mpr
  intro j
  change ContDiff ℝ ∞ (fun w : ℂ × ℂ => ![2*(w.1.re*w.2.im-w.1.im*w.2.re),
    2*(w.1.re*w.2.re+w.1.im*w.2.im), Complex.normSq w.2 - Complex.normSq w.1] j)
  have ur : ContDiff ℝ ∞ (fun w : ℂ × ℂ => w.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
  have ui : ContDiff ℝ ∞ (fun w : ℂ × ℂ => w.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
  have vr : ContDiff ℝ ∞ (fun w : ℂ × ℂ => w.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have vi : ContDiff ℝ ∞ (fun w : ℂ × ℂ => w.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Complex.normSq_apply]
  · exact contDiff_const.mul ((ur.mul vi).sub (ui.mul vr))
  · exact contDiff_const.mul ((ur.mul vr).add (ui.mul vi))
  · exact ((vr.mul vr).add (vi.mul vi)).sub ((ur.mul ur).add (ui.mul ui))

theorem current_smul (s : ℝ) (u v : ℂ) : current (s • u) (s • v) = s^2 • current u v := by
  ext j
  fin_cases j <;> simp [current, Complex.normSq_apply, smul_eq_mul] <;> ring

theorem field_smooth (psi : Space → V) (hs : ContDiffOn ℝ ∞ psi {x : Space | 0 < x 2}) :
    ContDiffOn ℝ ∞ (fun x => current (sector1 (psi x)).1 (sector1 (psi x)).2) {x : Space | 0 < x 2} := by
  simp only [← left_eq, ← right_eq]
  exact current_smooth.comp_contDiffOn (((coeff 0 1).contDiff.comp_contDiffOn hs).prodMk
    ((coeff 6 3).contDiff.comp_contDiffOn hs))

theorem field_scaling (lambda : ℝ) (H : E → V) (c : ℝ) (hc : 0 < c) (x : Space) :
    current (sector1 (Input1SameClass.cone lambda H (c • x))).1 (sector1 (Input1SameClass.cone lambda H (c • x))).2 =
    c ^ (-2*lambda) • current (sector1 (Input1SameClass.cone lambda H x)).1 (sector1 (Input1SameClass.cone lambda H x)).2 := by
  rw [Input1StepAConeRows.cone_scaling lambda H c hc]
  simp only [← left_eq, ← right_eq, map_smul, current_smul]
  rw [← Real.rpow_mul_natCast hc.le (-lambda) 2]
  congr 2
  push_cast
  ring

theorem sector_of_trace (lambda : ℝ) (H : E → V)
    (hz : ∀ p ∈ upper, sector1 (Input1SameClass.cone lambda H p.val) = 0)
    (q : Space) (hq : 0 < q 2) : sector1 (Input1SameClass.cone lambda H q) = 0 := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  let p : Sphere := ⟨‖q‖⁻¹ • q, by
    simpa only [Metric.mem_sphere, dist_zero_right] using Input1ConeEquation061.normalized_norm q hq0⟩
  have hp : p ∈ upper := Input1ConeEquation061.normalized_upper q hq
  have hre : ‖q‖ • p.val = q := by
    change ‖q‖ • (‖q‖⁻¹ • q) = q
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq0), one_smul]
  have re : Input1SameClass.cone lambda H q = ‖q‖^(-lambda) • Input1SameClass.cone lambda H p.val := by
    simpa only [hre] using Input1StepAConeRows.cone_scaling lambda H ‖q‖ (norm_pos_iff.mpr hq0) p.val
  apply Prod.ext
  · rw [re, ← left_eq, map_smul, left_eq, hz p hp]
    simp
  · rw [re, ← right_eq, map_smul, right_eq, hz p hp]
    simp

end Input1Case1ConeData
#print axioms Input1Case1ConeData.field_scaling
#print axioms Input1Case1ConeData.sector_of_trace

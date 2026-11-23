import Input3FiniteSourceAction
import Input3CollarModes

open MeasureTheory Set GmOffDiagSym159 Input3SeparatedKernel
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3FiniteSourceAction

theorem mode_bound (i : Fin 5) (n : Lattice) {y : ℝ} (hy : 0 < y) (hy4 : y < 4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ioo (0:ℝ) 4, ∀ k l : Fin 24,
      ‖((s⁻¹ : ℝ):ℂ) * coeff i y s n k l‖ ≤ B := by
  let c := min (y/2) ((4-y)/2)
  have hc : 0 < c := lt_min (half_pos hy) (half_pos (sub_pos.mpr hy4))
  have h₁ : c ≤ y/2 := min_le_left _ _
  have h₂ : c ≤ (4-y)/2 := min_le_right _ _
  obtain ⟨b,_,hb,hlo,hhi⟩ := Input3CollarModes.envelope y hy hy4
  obtain ⟨A,hA,hm⟩ := Input3UniformModes.entry_growth c hc (by linarith)
  let K := A*(1+∑ j : Fin 3, |(n j:ℝ)|)
  have hk : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨max (b n) (c⁻¹*(max (b n) K)),le_trans (hb n) (le_max_left ..),?_⟩
  intro s hs k l
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs.1)]
  by_cases hlow : s ≤ y/2
  · have h := (Input3UniformModes.entry_le _ k l).trans (hlo i s hs.1 hlow n)
    exact (calc s⁻¹ * ‖coeff i y s n k l‖ ≤ s⁻¹*(s*b n) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs.1.le)
                _ = b n := by field_simp [hs.1.ne']).trans (le_max_left ..)
  have hcs : c ≤ s := h₁.trans (lt_of_not_ge hlow).le
  have hupper : ‖coeff i y s n k l‖ ≤ max (b n) K := by
    by_cases hu : (4+y)/2 ≤ s
    · exact ((Input3UniformModes.entry_le _ k l).trans (hhi i s hu hs.2.le n)).trans (le_max_left ..)
    · exact (hm i y s (by linarith) (by linarith) hcs (by linarith) n k l).trans (le_max_right ..)
  exact (mul_le_mul ((inv_le_inv₀ hs.1 hc).mpr hcs) hupper (norm_nonneg _) (inv_nonneg.mpr hc.le)).trans (le_max_right ..)

attribute [local irreducible] mult kPlus kMinus

private theorem branch_meas (f : ℝ → ℝ → M24) (i : Fin 5) (n : Lattice) {y : ℝ} (hy : 0 < y) (k l : Fin 24)
    (hF : ContinuousOn (fun z : ℝ × ℝ => mult i (f z.1 z.2) n z.1) (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ))) :
    AEStronglyMeasurable (fun s => mult i (f y s) n y k l) (volume.restrict (Ioo 0 4)) := by
  have hxy : ContinuousOn (fun s : ℝ => (y,s)) (Ioo (0:ℝ) 4) := (continuous_const.prodMk continuous_id).continuousOn
  have hm : MapsTo (fun s : ℝ => (y,s)) (Ioo (0:ℝ) 4) (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) := fun s hs => ⟨hy,hs.1⟩
  have h := hF.comp hxy hm
  exact ((continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn h)).aestronglyMeasurable measurableSet_Ioo

theorem mode_measurable (i : Fin 5) (n : Lattice) {y : ℝ} (hy : 0 < y) (k l : Fin 24) :
    AEStronglyMeasurable (fun s : ℝ => ((s⁻¹:ℝ):ℂ) * coeff i y s n k l) (volume.restrict (Ioo 0 4)) := by
  have hL := branch_meas (kPlus n) i n hy k l (GmKernelContinuity251.mult_kPlus_continuousOn251 i n)
  have hR := branch_meas (kMinus n) i n hy k l (GmKernelContinuity251.mult_kMinus_continuousOn251 i n)
  have h : AEStronglyMeasurable (fun s => coeff i y s n k l) (volume.restrict (Ioo 0 4)) := by
    apply (AEStronglyMeasurable.piecewise (s := Iic y) measurableSet_Iic hL.restrict hR.restrict).congr
    apply Filter.Eventually.of_forall
    intro s
    by_cases hs : s ≤ y <;> simp only [mem_Iic,coeff,Set.piecewise,hs,if_true,if_false]
  exact (Complex.continuous_ofReal.measurable.comp measurable_inv).aestronglyMeasurable.mul h

end Input3FiniteSourceAction

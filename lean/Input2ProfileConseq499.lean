import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false

open MeasureTheory Metric
open scoped ENNReal

namespace Input2ProfileConseq499

theorem mean_stronglyMeasurable (H : ℝ × ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hH : StronglyMeasurable H) :
    StronglyMeasurable (fun b : ℝ => (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi), H (b, s)) := by
  have hp : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt (mul_pos (by norm_num) Real.pi_pos)
  simp_rw [intervalIntegral.integral_of_le hp]
  exact (hH.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 (2 * Real.pi)))).const_smul ((2 * Real.pi)⁻¹ : ℝ)

theorem profile_L2
    (x : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (v : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3)) (hv : StronglyMeasurable v)
    (hN : ∫⁻ n, ‖⇑x n‖ₑ ^ 2 ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ b in Set.Ioo (0 : ℝ) 1, ‖v b‖ₑ ^ 2) :
    LocallyIntegrableOn v (Set.Ioo (0 : ℝ) 1) ∧
      IntegrableOn (fun b => ‖v b‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
  have hx := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Lp.memLp x).2
  have hx' : ∫⁻ n, ‖x n‖ₑ ^ (2 : ℕ) ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) < ⊤ := by simpa using hx
  rw [hN] at hx'
  have hc : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) Real.pi_pos))
  have hf : ∫⁻ b in Set.Ioo (0 : ℝ) 1, ‖v b‖ₑ ^ (2 : ℕ) < ⊤ := by
    by_contra h
    have he := top_unique (le_of_not_gt h)
    rw [he, ENNReal.mul_top hc] at hx'
    exact (lt_irrefl _) hx'
  have hm : MemLp v 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine ⟨hv.aestronglyMeasurable, ?_⟩
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).2
    simpa using hf
  have hi : IntegrableOn v (Set.Ioo (0 : ℝ) 1) := hm.integrable (by norm_num)
  exact ⟨hi.locallyIntegrableOn,
    hm.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)⟩

theorem eq_zero_of_profile
    (x : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (v : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hN : ∫⁻ n, ‖⇑x n‖ₑ ^ 2 ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ b in Set.Ioo (0 : ℝ) 1, ‖v b‖ₑ ^ 2)
    (Vf : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hVv : ∀ᵐ b ∂(volume : Measure ℝ), b ∈ Set.Ioo (0 : ℝ) 1 → v b = Vf b)
    (hV0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), Vf t = 0) :
    x = 0 := by
  have heq : ∀ᵐ b ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), v b = Vf b :=
    (ae_restrict_iff' measurableSet_Ioo).2 hVv
  have hv0 : ∀ᵐ b ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), v b = 0 := by
    filter_upwards [heq, hV0] with b hb hb0
    exact hb.trans hb0
  have hz : ∫⁻ b in Set.Ioo (0 : ℝ) 1, ‖v b‖ₑ ^ (2 : ℕ) = 0 := by
    calc
      _ = ∫⁻ b in Set.Ioo (0 : ℝ) 1, (0 : ℝ≥0∞) :=
        lintegral_congr_ae (hv0.mono (fun b hb => by simp [hb]))
      _ = 0 := lintegral_zero
  rw [hz, mul_zero] at hN
  have hx0 := (lintegral_eq_zero_iff' ((Lp.aestronglyMeasurable x).enorm.pow_const 2)).1 hN
  apply Lp.eq_zero_iff_ae_eq_zero.2
  filter_upwards [hx0] with n hn
  simpa using hn

end Input2ProfileConseq499

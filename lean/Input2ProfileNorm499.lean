import CirclePairing1416
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Notation

set_option autoImplicit false

open MeasureTheory Metric
open scoped ENNReal

namespace Input2ProfileNorm499

theorem profile_norm_lintegral
    (hmap : Measure.map (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) =
    Measure.map (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (W : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hWn : ∀ (s : ℝ) (z : EuclideanSpace ℂ (Fin 8 × Fin 3)), ‖W s z‖ = ‖z‖)
    (k : ℤ)
    (x : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (Xt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 8 × Fin 3)) (hXt : StronglyMeasurable Xt)
    (hXtx : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Xt (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}] ⇑x)
    (H : ℝ × ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3)) (hHm : StronglyMeasurable H)
    (hH : ∀ p : ℝ × ℝ, H p = CirclePairing1416.phase k p.2 • W (-p.2)
      (Xt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])))
    (v : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hrec : ∀ᵐ b ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), ∀ᵐ θ ∂(volume : Measure ℝ),
      H (b, θ) = v b) :
    ∫⁻ n, ‖⇑x n‖ₑ ^ 2 ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ b in Set.Ioo (0 : ℝ) 1, ‖v b‖ₑ ^ 2 := by
  let Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2,
        Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]
  have hQc : Continuous Q := by
    apply (PiLp.continuous_equiv_symm 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Q] <;> fun_prop
  have hnorm (p : ℝ × ℝ) : ‖Xt (Q p)‖ₑ = ‖H p‖ₑ := by
    have hp : ‖CirclePairing1416.phase k p.2‖ = 1 := by
      unfold CirclePairing1416.phase
      have he : (k : ℂ) * (p.2 : ℂ) = (((k : ℝ) * p.2 : ℝ) : ℂ) := by push_cast; rfl
      rw [he, Complex.norm_exp_ofReal_mul_I]
    have hn : ‖H p‖ = ‖Xt (Q p)‖ := by
      rw [hH p, norm_smul, hp, one_mul, hWn]
    simpa only [ofReal_norm_eq_enorm] using congrArg ENNReal.ofReal hn.symm
  have hm : Measurable (fun n => ‖Xt n‖ₑ ^ 2) := by
    simpa only [enorm_norm] using hXt.norm.measurable.enorm.pow_const 2
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
    {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}
  calc
    _ = ∫⁻ n, ‖Xt (n : EuclideanSpace ℝ (Fin 3))‖ₑ ^ 2 ∂μ :=
      lintegral_congr_ae (hXtx.symm.fun_comp (fun z => ‖z‖ₑ ^ 2))
    _ = ∫⁻ n, ‖Xt n‖ₑ ^ 2 ∂Measure.map Subtype.val μ :=
      (lintegral_map hm measurable_subtype_coe).symm
    _ = ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        ‖Xt (Q p)‖ₑ ^ 2 := by
      rw [← hmap]
      exact lintegral_map hm hQc.measurable
    _ = ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi), ‖H p‖ₑ ^ 2 := by
      apply lintegral_congr
      intro p
      rw [hnorm]
    _ = ∫⁻ b in Set.Ioo (0 : ℝ) 1, ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ‖H (b, θ)‖ₑ ^ 2 := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      apply lintegral_prod
      simpa only [enorm_norm] using (hHm.norm.measurable.enorm.pow_const 2).aemeasurable
    _ = ∫⁻ b in Set.Ioo (0 : ℝ) 1, ‖v b‖ₑ ^ 2 * ENNReal.ofReal (2 * Real.pi) := by
      apply lintegral_congr_ae
      filter_upwards [hrec] with b hb
      calc
        _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖v b‖ₑ ^ 2 := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_of_ae hb] with θ hθ
          rw [hθ]
        _ = _ := by simp [Real.volume_Ioo, Real.pi_pos.le]
    _ = _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

end Input2ProfileNorm499

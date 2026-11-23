import Input2ProfileInvariant497
import Input2ProfileInvariantB497
import Input2HinvProduct491
import Input2ProfileNorm499

set_option autoImplicit false

open MeasureTheory Metric
open scoped ENNReal

namespace Input2ProfilePackage505

private theorem mean_stronglyMeasurable (H : ℝ × ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hH : StronglyMeasurable H) :
    StronglyMeasurable (fun b : ℝ => (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi), H (b, s)) := by
  have hp : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt (mul_pos (by norm_num) Real.pi_pos)
  simp_rw [intervalIntegral.integral_of_le hp]
  exact (hH.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 (2 * Real.pi)))).const_smul ((2 * Real.pi)⁻¹ : ℝ)

theorem profile_package
    (D : KWCircle.Datum (F := EuclideanSpace ℂ (Fin 8 × Fin 3))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (hWc : Continuous D.W)
    (hρ : ∀ (s : ℝ) (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ((D.rho s n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.cos s * (n : EuclideanSpace ℝ (Fin 3)) 0 + Real.sin s * (n : EuclideanSpace ℝ (Fin 3)) 1,
            -(Real.sin s * (n : EuclideanSpace ℝ (Fin 3)) 0) + Real.cos s * (n : EuclideanSpace ℝ (Fin 3)) 1,
            (n : EuclideanSpace ℝ (Fin 3)) 2])
    (hmap : Measure.map (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) =
    Measure.map (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (k : ℤ)
    (x : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (hx : ∀ t : ℝ, D.U t x = CirclePairing1416.phase k t • x)
    (Xt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 8 × Fin 3)) (hXt : StronglyMeasurable Xt)
    (hXtx : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Xt (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}] ⇑x)
    (H : ℝ × ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hH : ∀ p : ℝ × ℝ, H p = CirclePairing1416.phase k p.2 • D.W (-p.2)
      (Xt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))) :
    StronglyMeasurable H ∧
      ∃ v : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3), StronglyMeasurable v ∧
        (∀ᵐ b ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), ∀ᵐ θ ∂(volume : Measure ℝ),
          H (b, θ) = v b) ∧
        ∫⁻ n, ‖⇑x n‖ₑ ^ 2 ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
            {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) =
          ENNReal.ofReal (2 * Real.pi) * ∫⁻ b in Set.Ioo (0 : ℝ) 1, ‖v b‖ₑ ^ 2 := by
  obtain ⟨hHm, hper⟩ := Input2ProfileInvariant497.profile_measurable_periodic D hWc k Xt hXt H hH
  have hinv := Input2ProfileInvariantB497.profile_shift_invariant D hρ hmap k x hx Xt hXt hXtx H hH
  let v : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3) :=
    fun b => (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi), H (b, s)
  have hrec := Input2HinvProduct491.ae_eq_angular_mean H hHm hper hinv
  have hvm : StronglyMeasurable v := mean_stronglyMeasurable H hHm
  have hN := Input2ProfileNorm499.profile_norm_lintegral hmap D.W D.W_norm k x Xt hXt hXtx H hHm hH v hrec
  exact ⟨hHm, v, hvm, hrec, hN⟩

end Input2ProfilePackage505

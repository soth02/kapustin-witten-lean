import HardyVector751
import HardyTail751
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter intervalIntegral
open scoped Topology
namespace KerRealStep5HardyPrimitiveFlux751

theorem norm_energy_as_div {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    ‖a⁻¹ • v‖^2 = (‖v‖ / a)^2 := by
  simp [norm_smul, Real.norm_eq_abs, div_eq_mul_inv, mul_pow, inv_pow, sq_abs, mul_comm]

theorem vector_energy_local {n : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    (V : ℝ → EuclideanSpace ℝ (Fin n)) (hV : Continuous V) (d : ℝ) :
    IntegrableOn (fun x => ‖(x^k)⁻¹ • V x‖^2) (Ioc c d) := by
  simp_rw [norm_energy_as_div]
  by_cases hcd : c ≤ d
  · have hne : ∀ x ∈ uIcc c d, x^k ≠ 0 := by
      intro x hx; rw [uIcc_of_le hcd] at hx
      exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hc hx.1))
    exact (((hV.norm.continuousOn.div (continuousOn_id.pow k) hne).pow 2).intervalIntegrable).1
  · have he : Ioc c d = ∅ := Ioc_eq_empty (not_lt_of_ge (le_of_not_ge hcd))
    simp [he]

theorem hardy_vector_tail_one {n : ℕ} {c : ℝ}
    {V E : ℝ → EuclideanSpace ℝ (Fin n)}
    (hc : 0 < c) (hV : Continuous V) (hE : Continuous E)
    (hd : ∀ x, c ≤ x → HasDerivAt V (E x) x) (hVc : V c = 0)
    (hEi : IntegrableOn (fun x => ‖E x‖^2) (Ioi c)) :
    IntegrableOn (fun x => ‖x⁻¹ • V x‖^2) (Ioi c) ∧
      (∫ x in Ioi c, ‖x⁻¹ • V x‖^2) ≤ 4 * ∫ x in Ioi c, ‖E x‖^2 := by
  have hlocal := vector_energy_local hc 1 V hV
  simp only [pow_one] at hlocal
  apply ray_bound_of_finite (by norm_num) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    hlocal hEi
  intro d hcd
  exact hardy_vector_finite_one hc hcd hV.continuousOn hE.continuousOn
    (fun x hx => hd x (by rw [uIcc_of_le hcd] at hx; exact hx.1)) hVc

theorem hardy_vector_tail_two {n : ℕ} {c : ℝ}
    {V E : ℝ → EuclideanSpace ℝ (Fin n)}
    (hc : 0 < c) (hV : Continuous V) (hE : Continuous E)
    (hd : ∀ x, c ≤ x → HasDerivAt V (E x) x) (hVc : V c = 0)
    (hEi : IntegrableOn (fun x => ‖x⁻¹ • E x‖^2) (Ioi c)) :
    IntegrableOn (fun x => ‖(x^2)⁻¹ • V x‖^2) (Ioi c) ∧
      (∫ x in Ioi c, ‖(x^2)⁻¹ • V x‖^2) ≤
        (4/9 : ℝ) * ∫ x in Ioi c, ‖x⁻¹ • E x‖^2 := by
  apply ray_bound_of_finite (by norm_num) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (vector_energy_local hc 2 V hV) hEi
  intro d hcd
  exact hardy_vector_finite_two hc hcd hV.continuousOn hE.continuousOn
    (fun x hx => hd x (by rw [uIcc_of_le hcd] at hx; exact hx.1)) hVc

end KerRealStep5HardyPrimitiveFlux751

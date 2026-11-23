import HardyFinite751
set_option autoImplicit false
noncomputable section
open MeasureTheory Set intervalIntegral
namespace KerRealStep5HardyPrimitiveFlux751

theorem sum_coord_energy {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    ‖a⁻¹ • v‖^2 = ∑ i : Fin n, (v i / a)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  simp [div_eq_mul_inv, mul_comm, mul_pow, inv_pow, sq_abs]

theorem coord_energy_intervalIntegrable {n : ℕ} {c d : ℝ}
    (hc : 0 < c) (hcd : c ≤ d) (k : ℕ) (V : ℝ → EuclideanSpace ℝ (Fin n))
    (hV : ContinuousOn V (uIcc c d)) (i : Fin n) :
    IntervalIntegrable (fun x => (V x i / x^k)^2) volume c d := by
  have hne : ∀ x ∈ uIcc c d, x^k ≠ 0 := by
    intro x hx; rw [uIcc_of_le hcd] at hx
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hc hx.1))
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hV).div
    (continuousOn_id.pow k) hne).pow 2 |>.intervalIntegrable

/-- Sum the real coordinate estimates in the actual Euclidean value norm.
`hs` is a family of scalar finite-interval inequalities, with no field or kernel
equation encoded in it. -/
theorem vector_bound_of_coords {n k l : ℕ} {c d C : ℝ}
    (hc : 0 < c) (hcd : c ≤ d) (V E : ℝ → EuclideanSpace ℝ (Fin n))
    (hV : ContinuousOn V (uIcc c d)) (hE : ContinuousOn E (uIcc c d))
    (hs : ∀ i, (∫ x in c..d, (V x i / x^k)^2) ≤
      C * ∫ x in c..d, (E x i / x^l)^2) :
    (∫ x in c..d, ‖(x^k)⁻¹ • V x‖^2) ≤
      C * ∫ x in c..d, ‖(x^l)⁻¹ • E x‖^2 := by
  simp_rw [sum_coord_energy]
  rw [intervalIntegral.integral_finset_sum (fun i _ => coord_energy_intervalIntegrable hc hcd k V hV i),
    intervalIntegral.integral_finset_sum (fun i _ => coord_energy_intervalIntegrable hc hcd l E hE i),
    Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hs i)

theorem hardy_vector_finite_one {n : ℕ} {c d : ℝ}
    {V E : ℝ → EuclideanSpace ℝ (Fin n)} (hc : 0 < c) (hcd : c ≤ d)
    (hV : ContinuousOn V (uIcc c d)) (hE : ContinuousOn E (uIcc c d))
    (hd : ∀ x ∈ uIcc c d, HasDerivAt V (E x) x) (hVc : V c = 0) :
    (∫ x in c..d, ‖x⁻¹ • V x‖^2) ≤ 4 * ∫ x in c..d, ‖E x‖^2 := by
  have h := vector_bound_of_coords (k := 1) (l := 0) hc hcd V E hV hE (C := 4) (by
    intro i
    have hcV := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hV
    have hcE := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hE
    have hd' : ∀ x ∈ uIcc c d, HasDerivAt (fun x => V x i) (E x i) x := by
      intro x hx
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt x (hd x hx)
    have hv' : V c i = 0 := by rw [hVc]; rfl
    simpa only [pow_one, pow_zero, div_one] using hardy_finite_one hc hcd hcV hcE hd' hv')
  simpa only [pow_one, pow_zero, inv_one, one_smul] using h

theorem hardy_vector_finite_two {n : ℕ} {c d : ℝ}
    {V E : ℝ → EuclideanSpace ℝ (Fin n)} (hc : 0 < c) (hcd : c ≤ d)
    (hV : ContinuousOn V (uIcc c d)) (hE : ContinuousOn E (uIcc c d))
    (hd : ∀ x ∈ uIcc c d, HasDerivAt V (E x) x) (hVc : V c = 0) :
    (∫ x in c..d, ‖(x^2)⁻¹ • V x‖^2) ≤ (4/9 : ℝ) * ∫ x in c..d, ‖x⁻¹ • E x‖^2 := by
  have h := vector_bound_of_coords (k := 2) (l := 1) hc hcd V E hV hE (C := 4/9) (by
    intro i
    have hcV := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hV
    have hcE := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hE
    have hd' : ∀ x ∈ uIcc c d, HasDerivAt (fun x => V x i) (E x i) x := by
      intro x hx
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt x (hd x hx)
    have hv' : V c i = 0 := by rw [hVc]; rfl
    simpa only [pow_one] using hardy_finite_two hc hcd hcV hcE hd' hv')
  simpa only [pow_one] using h

end KerRealStep5HardyPrimitiveFlux751

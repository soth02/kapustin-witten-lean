import KernelProductMajorant

/-! An integrable compact majorant for the fractional kernel difference.
The coordinate hyperplanes are excluded only in the a.e. domination step. -/
set_option autoImplicit false
noncomputable section
namespace KWFractionalMajorant
open KWTargetPerturbation MeasureTheory Set Filter Real
open scoped Topology

def positiveLine (R : ℝ) : ℝ → ℝ :=
  (Ioc 0 R).indicator (fun t : ℝ => t ^ (-5/6 : ℝ))

def lineMajorant (R t : ℝ) : ℝ := positiveLine R t + positiveLine R (-t)

def productMajorant (R : ℝ) (x : Point) : ℝ := ∏ i : Fin 4, lineMajorant R (x i)

theorem positive_line_integrable (R : ℝ) : Integrable (positiveLine R) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-5/6 : ℝ)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact hi.1.integrable_indicator measurableSet_Ioc

theorem line_integrable (R : ℝ) : Integrable (lineMajorant R) :=
  (positive_line_integrable R).add (positive_line_integrable R).comp_neg

theorem product_integrable (R : ℝ) : Integrable (productMajorant R) :=
  Integrable.fintype_prod (fun _ : Fin 4 => line_integrable R)

theorem line_nonneg (R t : ℝ) : 0 ≤ lineMajorant R t := by
  apply add_nonneg <;> apply indicator_nonneg <;> intro x hx
  all_goals exact Real.rpow_nonneg hx.1.le _

theorem product_nonneg (R : ℝ) (x : Point) : 0 ≤ productMajorant R x :=
  Finset.prod_nonneg (fun i _ => line_nonneg R (x i))

theorem line_on_box (R t : ℝ) (ht : t ≠ 0) (hR : |t| ≤ R) :
    lineMajorant R t = |t| ^ (-5/6 : ℝ) := by
  by_cases hp : 0 < t
  · have hm : t ∈ Ioc 0 R := ⟨hp, by simpa [abs_of_pos hp] using hR⟩
    have hn : -t ∉ Ioc 0 R := by intro h; linarith [h.1]
    simp [lineMajorant, positiveLine, hm, hn, abs_of_pos hp]
  · have hn : t < 0 := lt_of_le_of_ne (le_of_not_gt hp) ht
    have hm : -t ∈ Ioc 0 R := ⟨by linarith, by simpa [abs_of_neg hn] using hR⟩
    have hz : t ∉ Ioc 0 R := by intro h; linarith [h.1]
    simp [lineMajorant, positiveLine, hm, hz, abs_of_neg hn]

theorem inverse_power_bound (R : ℝ) (x : Point) (hR : ‖x‖ ≤ R)
    (hx : ∀ i : Fin 4, x i ≠ 0) : ‖x‖ ^ (-10/3 : ℝ) ≤ productMajorant R x := by
  have hi (i : Fin 4) : ‖x‖ ^ (-5/6 : ℝ) ≤ lineMajorant R (x i) := by
    rw [line_on_box R (x i) (hx i) ((norm_le_pi_norm x i).trans hR)]
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (hx i)) (norm_le_pi_norm x i)
      (by norm_num)
  have h := Finset.prod_le_prod
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => Real.rpow_nonneg (norm_nonneg x) (-5/6))
    (fun i _ => hi i)
  have hp : (‖x‖ ^ (-5/6 : ℝ)) ^ 4 = ‖x‖ ^ (-10/3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
    norm_num
  simpa [productMajorant, hp] using h

theorem ae_inverse_power_bound (R : ℝ) :
    ∀ᵐ x : Point, ‖x‖ ≤ R → ‖x‖ ^ (-10/3 : ℝ) ≤ productMajorant R x := by
  filter_upwards [KWKernelProductMajorant.ae_coordinates_nonzero] with x hx
  exact fun hR => inverse_power_bound R x hR hx

theorem ae_reflected_inverse_power_bound (R : ℝ) (a : Point) :
    ∀ᵐ x : Point, ‖a - x‖ ≤ R →
      ‖a - x‖ ^ (-10/3 : ℝ) ≤ productMajorant R (a - x) := by
  have he : ∀ᵐ x : Point, ∀ i : Fin 4, x i ≠ a i := by
    rw [ae_all_iff]
    intro i
    exact Measure.ae_eval_ne (fun _ : Fin 4 => (volume : Measure ℝ)) i (a i)
  filter_upwards [he] with x hx
  intro hR
  exact inverse_power_bound R (a - x) hR
    (fun i => sub_ne_zero.mpr (Ne.symm (hx i)))

end KWFractionalMajorant

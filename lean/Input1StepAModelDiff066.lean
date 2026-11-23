import Input1HiggsTDeriv063
set_option autoImplicit false
open KWKerRealSourceBindCore717
namespace Input1StepAModelDiff066

/-- Coordinate projections of `Space` are differentiable. -/
theorem coord_differentiableAt (q : Space) (k : Fin 3) :
    DifferentiableAt ℝ (fun x : Space => x k) q :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt

/-- The literal denominator `modelQ` is a polynomial, hence differentiable everywhere. -/
theorem modelQ_differentiableAt (q : Space) :
    DifferentiableAt ℝ (fun x : Space => modelQ x) q := by
  have hc := coord_differentiableAt q
  exact (((hc 0).pow 2).add ((hc 1).pow 2)).add (((hc 2).pow 2).const_mul (4/3 : ℝ))

/-- On `0 < q 2`, `modelQ q > 0`. -/
theorem modelQ_pos (q : Space) (hq : 0 < q 2) : 0 < modelQ q := by
  unfold modelQ; positivity

theorem modelHiggs_differentiableAt (q : Space) (hq : 0 < q 2) (k : Fin 3) :
    DifferentiableAt ℝ (fun x : Space => modelHiggs x k) q := by
  have hc := coord_differentiableAt q
  have hDen : DifferentiableAt ℝ (fun x : Space => 2 * x 2 * modelQ x) q :=
    ((hc 2).const_mul (2 : ℝ)).mul (modelQ_differentiableAt q)
  have hQpos := modelQ_pos q hq
  have hden : 2 * q 2 * modelQ q ≠ 0 := by positivity
  have hA : DifferentiableAt ℝ
      (fun x : Space => (x 0 ^ 2 - x 1 ^ 2) / (2 * x 2 * modelQ x)) q := by
    simpa only [div_eq_mul_inv] using (((hc 0).pow 2).sub ((hc 1).pow 2)).mul (hDen.inv hden)
  have hB : DifferentiableAt ℝ
      (fun x : Space => (2 * x 0 * x 1) / (2 * x 2 * modelQ x)) q := by
    simpa only [div_eq_mul_inv] using
      (((hc 0).const_mul (2 : ℝ)).mul (hc 1)).mul (hDen.inv hden)
  have hC : DifferentiableAt ℝ
      (fun x : Space => (x 0 ^ 2 + x 1 ^ 2 + 4 * x 2 ^ 2) / (2 * x 2 * modelQ x)) q := by
    simpa only [div_eq_mul_inv] using
      ((((hc 0).pow 2).add ((hc 1).pow 2)).add (((hc 2).pow 2).const_mul (4 : ℝ))).mul
        (hDen.inv hden)
  fin_cases k
  · exact (hA.neg.smul_const (sigma 0)).sub (hB.smul_const (sigma 1))
  · exact (hB.smul_const (sigma 0)).sub (hA.smul_const (sigma 1))
  · exact hC.neg.smul_const (sigma 2)

theorem modelConnection_differentiableAt (q : Space) (hq : 0 < q 2) (u : Fin 3) :
    DifferentiableAt ℝ (fun x : Space => modelConnection x u) q := by
  have hc := coord_differentiableAt q
  have hQd := modelQ_differentiableAt q
  have hQne : modelQ q ≠ 0 := (modelQ_pos q hq).ne'
  fin_cases u
  · have h : DifferentiableAt ℝ (fun x : Space => -x 1 / modelQ x) q := by
      simpa only [div_eq_mul_inv] using (hc 1).neg.mul (hQd.inv hQne)
    exact h.smul_const (sigma 2)
  · have h : DifferentiableAt ℝ (fun x : Space => x 0 / modelQ x) q := by
      simpa only [div_eq_mul_inv] using (hc 0).mul (hQd.inv hQne)
    exact h.smul_const (sigma 2)
  · show DifferentiableAt ℝ (fun x : Space => modelConnection x 2) q
    rw [show (fun x : Space => modelConnection x 2) = fun _ => (0 : Space) from
      funext modelConnection_y_zero]
    exact differentiableAt_const _

end Input1StepAModelDiff066

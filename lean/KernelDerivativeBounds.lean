import KernelPointwise

noncomputable section
namespace KWKernelDerivativeBounds
open KWTargetPerturbation KWPrincipalSymbol KWDiracKernel KWKernelPointwise
open KWStaticKWDerivatives (coordDeriv)

/-- The literal canonical derivative has fourth-order decay in every matrix
entry and direction. This bound is uniform in the regularization parameter. -/
theorem kernel_derivative_bound (epsilon : ℝ) (x : Point) (hx : x≠0)
    (i : Fin 4) (r c : Fin 8) :
    |coordDeriv (fun z => kernel epsilon z r c) x i| ≤ 17*‖x‖^(-4:ℝ) := by
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx
  have hq := denominator_pos_off_origin epsilon x hx
  have hbase : ‖x‖^2≤denominator epsilon x := by
    dsimp [denominator]
    linarith [coordinate_norm_sq_le_sum x,sq_nonneg epsilon]
  have hden2 : ‖x‖^4≤(denominator epsilon x)^2 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg ‖x‖) hbase 2
  have hden3 : ‖x‖^6≤(denominator epsilon x)^3 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg ‖x‖) hbase 3
  have hnum : |4*x i*numerator x r c| ≤ 16*‖x‖^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
    have h := mul_le_mul (show |x i|≤‖x‖ from norm_le_pi_norm x i)
      (numerator_bound x r c) (abs_nonneg _) (norm_nonneg x)
    nlinarith
  rw [kernel_partial epsilon x hq.ne']
  calc
    _ ≤ |symbol i c r/(denominator epsilon x)^2| +
        |4*x i*numerator x r c/(denominator epsilon x)^3| := abs_sub _ _
    _ = |symbol i c r|/(denominator epsilon x)^2 +
        |4*x i*numerator x r c|/(denominator epsilon x)^3 := by
      rw [abs_div,abs_div,abs_of_pos (pow_pos hq 2),abs_of_pos (pow_pos hq 3)]
    _ ≤ 1/(denominator epsilon x)^2 + (16*‖x‖^2)/(denominator epsilon x)^3 :=
      add_le_add (div_le_div_of_nonneg_right (symbol_bound i c r) (pow_pos hq 2).le)
        (div_le_div_of_nonneg_right hnum (pow_pos hq 3).le)
    _ ≤ 1/‖x‖^4 + (16*‖x‖^2)/‖x‖^6 :=
      add_le_add (div_le_div_of_nonneg_left (by norm_num) (pow_pos hn 4) hden2)
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hn 6) hden3)
    _ = 17*‖x‖^(-4:ℝ) := by
      have hp : ‖x‖^(-4:ℝ)=(‖x‖^(4:ℕ))⁻¹ := by
        rw [Real.rpow_neg hn.le]
        exact congrArg Inv.inv (Real.rpow_natCast ‖x‖ 4)
      rw [hp]
      field_simp [hn.ne']
      ring

theorem kernel_differentiable_off_origin (epsilon : ℝ) (x : Point) (hx : x≠0)
    (r c : Fin 8) : DifferentiableAt ℝ (fun z => kernel epsilon z r c) x := by
  exact ((numerator_smooth r c).contDiffAt.div
    ((denominator_smooth epsilon).contDiffAt.pow 2)
    (pow_ne_zero 2 (denominator_pos_off_origin epsilon x hx).ne')).differentiableAt (by simp)

theorem coordinate_derivative_eq_fderiv {f : Point→ℝ} {x : Point}
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    coordDeriv f x i = fderiv ℝ f x (Pi.single i 1) := by
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).deriv

/-- Four Pi coordinate bounds imply this finite operator-norm bound.
No identity between Pi and Euclidean derivative norms is asserted. -/
theorem scalar_linear_norm_four (L : Point→L[ℝ]ℝ) (B : ℝ) (hB : 0≤B)
    (h : ∀i:Fin 4,|L (Pi.single i 1)|≤B) : ‖L‖≤4*B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hz : z=∑i:Fin 4,(z i) • (Pi.single i (1:ℝ):Point) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_sum]
  calc
    _ ≤ ∑i:Fin 4,‖L ((z i) • (Pi.single i (1:ℝ):Point))‖ := norm_sum_le _ _
    _ ≤ ∑_i:Fin 4,‖z‖*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,norm_smul]
      exact mul_le_mul (norm_le_pi_norm z i) (h i) (abs_nonneg _) (norm_nonneg z)
    _ = (4*B)*‖z‖ := by simp; ring

theorem kernel_fderiv_bound (epsilon : ℝ) (x : Point) (hx : x≠0) (r c : Fin 8) :
    ‖fderiv ℝ (fun z=>kernel epsilon z r c) x‖≤68*‖x‖^(-4:ℝ) := by
  have h := scalar_linear_norm_four (fderiv ℝ (fun z=>kernel epsilon z r c) x)
    (17*‖x‖^(-4:ℝ)) (by positivity) (fun i=>by
      rw [← coordinate_derivative_eq_fderiv (kernel_differentiable_off_origin epsilon x hx r c)]
      exact kernel_derivative_bound epsilon x hx i r c)
  nlinarith

end KWKernelDerivativeBounds

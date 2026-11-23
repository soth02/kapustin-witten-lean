import Shell640
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace Inner650
abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def gamma (w : E) : ℝ := -1 / (4 * Real.pi * ‖w‖)
noncomputable def gammaD (w : E) : E →L[ℝ] ℝ :=
  (4 * Real.pi * ‖w‖ ^ 3)⁻¹ • innerSL ℝ w
lemma gamma_hasFDerivAt {w : E} (hw : w ≠ 0) : HasFDerivAt gamma (gammaD w) w := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h := ((hasDerivAt_inv hn).comp_hasFDerivAt w (Shell640.hasFDerivAt_norm' hw)).const_mul (-(4 * Real.pi)⁻¹)
  convert h using 1
  · ext z
    simp only [gamma]
    field_simp
  · ext v
    simp only [gammaD, ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul]
    field_simp
    <;> ring
    <;> simp
lemma gamma_fderiv_apply {w : E} (hw : w ≠ 0) (v : E) :
    fderiv ℝ gamma w v = ⟪w,v⟫_ℝ / (4 * Real.pi * ‖w‖ ^ 3) := by
  rw [(gamma_hasFDerivAt hw).fderiv]
  simp [gammaD, div_eq_mul_inv, mul_comm]
lemma gamma_contDiffAt {w : E} (hw : w ≠ 0) : ContDiffAt ℝ 2 gamma w := by
  have hn := (contDiffAt_norm ℝ hw : ContDiffAt ℝ 2 (fun z : E => ‖z‖) w)
  have h := hn.inv (norm_ne_zero_iff.2 hw)
  convert h.const_smul (-(4 * Real.pi)⁻¹) using 1
  ext z
  simp only [gamma, smul_eq_mul]
  field_simp
noncomputable def axis (i : Fin 3) : E := EuclideanSpace.single i 1
lemma axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis]
lemma axis_ne_zero (i : Fin 3) : axis i ≠ 0 := by
  intro h
  have := axis_norm i
  rw [h, norm_zero] at this
  norm_num at this
lemma first_test : HasFDerivAt gamma (gammaD (axis 0)) (axis 0) :=
  gamma_hasFDerivAt (axis_ne_zero 0)

noncomputable def innerMap : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
noncomputable def gammaH (w : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (4 * Real.pi * ‖w‖ ^ 3)⁻¹ • innerMap -
    (3 / (4 * Real.pi * ‖w‖ ^ 5)) • (innerSL ℝ w).smulRight (innerSL ℝ w)
lemma gammaD_hasFDerivAt {w : E} (hw : w ≠ 0) :
    HasFDerivAt gammaD (gammaH w) w := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpow := ((hasDerivAt_pow 3 ‖w‖).comp_hasFDerivAt w
    (Shell640.hasFDerivAt_norm' hw)).const_mul (4 * Real.pi)
  have hinv := (hasDerivAt_inv (show 4 * Real.pi * ‖w‖ ^ 3 ≠ 0 by positivity)).comp_hasFDerivAt w hpow
  have h := hinv.smul (innerMap.hasFDerivAt (x := w))
  convert h using 1
  ext u v
  simp only [gammaH, innerMap, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply,
      smul_eq_mul]
  field_simp
  <;> ring
  <;> simp
  <;> exact Or.inl rfl
lemma fderiv_gamma_eventually {w : E} (hw : w ≠ 0) :
    fderiv ℝ gamma =ᶠ[𝓝 w] gammaD := by
  filter_upwards [eventually_ne_nhds hw] with z hz
  exact (gamma_hasFDerivAt hz).fderiv
lemma gamma_second_apply {w : E} (hw : w ≠ 0) (u v : E) :
    fderiv ℝ (fderiv ℝ gamma) w u v =
      inner u v / (4 * Real.pi * ‖w‖ ^ 3) -
        3 * inner w u * inner w v / (4 * Real.pi * ‖w‖ ^ 5) := by
  rw [(fderiv_gamma_eventually hw).fderiv_eq, (gammaD_hasFDerivAt hw).fderiv]
  simp only [gammaH, innerMap, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply, smul_eq_mul]
  ring
lemma gamma_second_eval {w : E} (hw : w ≠ 0) (v : E) :
    fderiv ℝ (fun z => fderiv ℝ gamma z v) w v =
      fderiv ℝ (fderiv ℝ gamma) w v v := by
  have hc : DifferentiableAt ℝ (fderiv ℝ gamma) w :=
    ((gamma_contDiffAt hw).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt le_rfl
  rw [fderiv_clm_apply hc (differentiableAt_const v)]
  simp
lemma sum_axis_sq (w : E) : ∑ i : Fin 3, inner w (axis i) * inner w (axis i) = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  convert (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner w w using 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [EuclideanSpace.basisFun_apply, axis]
  rw [real_inner_comm (EuclideanSpace.single i 1) w]
lemma gamma_trace {w : E} (hw : w ≠ 0) :
    (∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ gamma z (axis i)) w (axis i)) = 0 := by
  simp only [gamma_second_eval hw, gamma_second_apply hw]
  have hi : ∀ i : Fin 3, (inner (axis i) (axis i) : ℝ) = 1 := by
    intro i
    rw [real_inner_self_eq_norm_sq, axis_norm, one_pow]
  simp only [hi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have he : (∑ i : Fin 3, 3 * inner w (axis i) * inner w (axis i) / (4 * Real.pi * ‖w‖ ^ 5)) =
      3 * ‖w‖ ^ 2 / (4 * Real.pi * ‖w‖ ^ 5) := by
    simp_rw [mul_assoc]
    rw [← Finset.sum_div, ← Finset.mul_sum, sum_axis_sq]
  rw [he]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  field_simp
  <;> ring
theorem gamma_jet_off_zero {w : E} (hw : w ≠ 0) :
    HasFDerivAt gamma (gammaD w) w ∧ ContDiffAt ℝ 2 gamma w ∧
      (∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ gamma z (axis i)) w (axis i)) = 0 :=
  ⟨gamma_hasFDerivAt hw, gamma_contDiffAt hw, gamma_trace hw⟩

theorem first_test_full :
    HasFDerivAt gamma (gammaD (axis 0)) (axis 0) ∧ ContDiffAt ℝ 2 gamma (axis 0) ∧
      (∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ gamma z (axis i)) (axis 0) (axis i)) = 0 :=
  gamma_jet_off_zero (axis_ne_zero 0)
end Inner650

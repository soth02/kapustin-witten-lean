import SeparationTail165

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace PoissonCapTail168
open PoissonC161

noncomputable def offCap (xi : E) (delta : ℝ) : Set S :=
  {w | delta ≤ dist (w : E) xi}

theorem offCap_closed (xi : E) (delta : ℝ) : IsClosed (offCap xi delta) :=
  isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)

theorem offCap_compact (xi : E) (delta : ℝ) : IsCompact (offCap xi delta) :=
  (offCap_closed xi delta).isCompact

theorem offCap_measurable (xi : E) (delta : ℝ) : MeasurableSet (offCap xi delta) :=
  (offCap_closed xi delta).measurableSet

theorem kernel_continuous (x : E) (hx : ‖x‖ < 1) : Continuous (areaKernel x) := by
  apply continuous_const.div
    (continuous_const.mul ((continuous_const.sub continuous_subtype_val).norm.pow 3))
  intro w
  have hw : ‖(w : E)‖ = 1 := by simpa using w.property
  have hne : x - (w : E) ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [he, hw] at hx
    exact (lt_irrefl _ hx)
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))

theorem kernel_integrable (x : E) (hx : ‖x‖ < 1) (xi : E) (delta : ℝ) :
    IntegrableOn (areaKernel x) (offCap xi delta) area := by
  letI : IsFiniteMeasure area := PoissonTail165.area_finite
  exact ContinuousOn.integrableOn_compact (μ := area)
    (K := offCap xi delta) (f := areaKernel x)
    (offCap_compact xi delta) (kernel_continuous x hx).continuousOn

theorem abs_kernel_integrable (x : E) (hx : ‖x‖ < 1) (xi : E) (delta : ℝ) :
    IntegrableOn (fun w => |areaKernel x w|) (offCap xi delta) area :=
  (kernel_integrable x hx xi delta).abs

theorem kernel_bound (xi x : E) (delta : ℝ) (hd : 0 < delta)
    (hx : dist x xi < delta / 2) (w : S) (hw : w ∈ offCap xi delta) :
    |areaKernel x w| ≤ |1 - ‖x‖ ^ 2| / (4 * Real.pi * (delta / 2) ^ 3) := by
  have hs : delta / 2 ≤ ‖x - (w : E)‖ := by
    simpa only [dist_eq_norm] using PoissonTail165.separation xi x delta w hx hw
  have hp : 0 < 4 * Real.pi * (delta / 2) ^ 3 := by positivity
  have hn : 0 < ‖x - (w : E)‖ := lt_of_lt_of_le (by positivity) hs
  have hp' : 0 < 4 * Real.pi * ‖x - (w : E)‖ ^ 3 := by positivity
  rw [areaKernel, abs_div, abs_of_pos hp']
  exact div_le_div_of_nonneg_left (abs_nonneg _) hp
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 3) (by positivity))

theorem integral_bound (xi x : E) (delta : ℝ) (hd : 0 < delta)
    (hx : dist x xi < delta / 2) :
    ‖∫ w in offCap xi delta, |areaKernel x w| ∂area‖ ≤
      (|1 - ‖x‖ ^ 2| / (4 * Real.pi * (delta / 2) ^ 3)) *
        (area.restrict (offCap xi delta)).real Set.univ := by
  letI : IsFiniteMeasure area := PoissonTail165.area_finite
  apply norm_integral_le_of_norm_le_const (μ := area.restrict (offCap xi delta))
  filter_upwards [ae_restrict_mem (offCap_measurable xi delta)] with w hw
  simpa only [Real.norm_eq_abs, abs_abs] using kernel_bound xi x delta hd hx w hw

theorem integral_bound_uniform (xi x : E) (delta : ℝ) (hd : 0 < delta)
    (hx : dist x xi < delta / 2) :
    ‖∫ w in offCap xi delta, |areaKernel x w| ∂area‖ ≤
      (1 / (delta / 2) ^ 3) * |1 - ‖x‖ ^ 2| := by
  letI : IsFiniteMeasure area := PoissonTail165.area_finite
  have hm : (area.restrict (offCap xi delta)).real Set.univ ≤ 4 * Real.pi := by
    rw [measureReal_restrict_apply_univ, ← sphere_area]
    exact measureReal_mono (Set.subset_univ _)
  calc
    _ ≤ (|1 - ‖x‖ ^ 2| / (4 * Real.pi * (delta / 2) ^ 3)) *
        (area.restrict (offCap xi delta)).real Set.univ := integral_bound xi x delta hd hx
    _ ≤ (|1 - ‖x‖ ^ 2| / (4 * Real.pi * (delta / 2) ^ 3)) * (4 * Real.pi) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by field_simp [ne_of_gt hd, Real.pi_ne_zero] <;> ring

theorem cap_tail (xi : E) (hxi : ‖xi‖ = 1) (delta : ℝ) (hd : 0 < delta) :
    Tendsto (fun x : E => ∫ w in offCap xi delta, |areaKernel x w| ∂area)
      (nhdsWithin xi (Metric.ball 0 1)) (nhds 0) := by
  have hnum : Tendsto (fun x : E => |1 - ‖x‖ ^ 2|)
      (nhdsWithin xi (Metric.ball 0 1)) (nhds 0) := by
    have hc : Continuous (fun x : E => |1 - ‖x‖ ^ 2|) := by fun_prop
    simpa [hxi] using (hc.continuousAt (x := xi)).tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin xi (Metric.ball 0 1) ≤ nhds xi)
  apply squeeze_zero_norm' _
    (by simpa using ((hnum.div_const (4 * Real.pi * (delta / 2) ^ 3)).mul_const
      ((area.restrict (offCap xi delta)).real Set.univ)))
  have hn : ∀ᶠ x : E in nhdsWithin xi (Metric.ball 0 1), dist x xi < delta / 2 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds xi (by positivity))
  filter_upwards [hn] with x hx
  simpa using integral_bound xi x delta hd hx

theorem sign_abs_le (r : ℝ) : |sign r| ≤ 1 := by
  unfold sign
  split_ifs <;> norm_num

theorem sign_error_bound (xi : E) (w : S) :
    |sign ((w : E) 2) - sign (xi 2)| ≤ 2 := by
  calc
    _ ≤ |sign ((w : E) 2)| + |sign (xi 2)| := abs_sub _ _
    _ ≤ 2 := by linarith [sign_abs_le ((w : E) 2), sign_abs_le (xi 2)]

theorem sign_measurable : Measurable sign := by
  unfold sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

noncomputable def signedError (xi x : E) (w : S) : ℝ :=
  (sign ((w : E) 2) - sign (xi 2)) * areaKernel x w

theorem signedError_integrable (xi x : E) (hx : ‖x‖ < 1) (delta : ℝ) :
    IntegrableOn (signedError xi x) (offCap xi delta) area := by
  have hm : Measurable (fun w : S => sign ((w : E) 2) - sign (xi 2)) := by
    apply Measurable.sub _ measurable_const
    have hc : Continuous (fun w : S => (w : E) 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : E →L[ℝ] ℝ).continuous.comp continuous_subtype_val
    exact sign_measurable.comp hc.measurable
  exact (kernel_integrable x hx xi delta).bdd_mul hm.aestronglyMeasurable
    ⟨2, fun w => by simpa only [Real.norm_eq_abs] using sign_error_bound xi w⟩

theorem signed_integral_bound (xi x : E) (delta : ℝ) (hd : 0 < delta)
    (hx : dist x xi < delta / 2) :
    ‖∫ w in offCap xi delta, signedError xi x w ∂area‖ ≤
      (2 * (|1 - ‖x‖ ^ 2| / (4 * Real.pi * (delta / 2) ^ 3))) *
        (area.restrict (offCap xi delta)).real Set.univ := by
  letI : IsFiniteMeasure area := PoissonTail165.area_finite
  apply norm_integral_le_of_norm_le_const (μ := area.restrict (offCap xi delta))
  filter_upwards [ae_restrict_mem (offCap_measurable xi delta)] with w hw
  change |(sign ((w : E) 2) - sign (xi 2)) * areaKernel x w| ≤ _
  rw [abs_mul]
  exact mul_le_mul (sign_error_bound xi w) (kernel_bound xi x delta hd hx w hw)
    (abs_nonneg _) (by norm_num)

theorem signed_tail (xi : E) (hxi : ‖xi‖ = 1) (delta : ℝ) (hd : 0 < delta) :
    Tendsto (fun x : E => ∫ w in offCap xi delta, signedError xi x w ∂area)
      (nhdsWithin xi (Metric.ball 0 1)) (nhds 0) := by
  have hnum : Tendsto (fun x : E => |1 - ‖x‖ ^ 2|)
      (nhdsWithin xi (Metric.ball 0 1)) (nhds 0) := by
    have hc : Continuous (fun x : E => |1 - ‖x‖ ^ 2|) := by fun_prop
    simpa [hxi] using (hc.continuousAt (x := xi)).tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin xi (Metric.ball 0 1) ≤ nhds xi)
  apply squeeze_zero_norm' _
    (by simpa using (((hnum.div_const (4 * Real.pi * (delta / 2) ^ 3)).const_mul 2).mul_const
      ((area.restrict (offCap xi delta)).real Set.univ)))
  have hn : ∀ᶠ x : E in nhdsWithin xi (Metric.ball 0 1), dist x xi < delta / 2 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds xi (by positivity))
  filter_upwards [hn] with x hx
  simpa using signed_integral_bound xi x delta hd hx

theorem sign_locality (xi : E) (hz : xi 2 ≠ 0) (w : S)
    (hw : dist (w : E) xi < |xi 2| / 2) : sign ((w : E) 2) = sign (xi 2) := by
  have hn := PiLp.norm_apply_le ((w : E) - xi) (2 : Fin 3)
  change |(w : E) 2 - xi 2| ≤ ‖(w : E) - xi‖ at hn
  rw [dist_eq_norm] at hw
  have hab := abs_lt.mp (lt_of_le_of_lt hn hw)
  by_cases hneg : xi 2 < 0
  · rw [abs_of_neg hneg] at hab
    have hwneg : (w : E) 2 < 0 := by linarith [hab.2]
    simp [sign, hneg, hwneg]
  · have hpos : 0 < xi 2 := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hz)
    rw [abs_of_pos hpos] at hab
    have hwpos : 0 < (w : E) 2 := by linarith [hab.1]
    simp [sign, hneg, hpos, hwpos, not_lt_of_ge (le_of_lt hwpos)]

theorem off_equator_consumer (xi : E) (hxi : ‖xi‖ = 1) (hz : xi 2 ≠ 0) :
    ∃ delta : ℝ, 0 < delta ∧
      (∀ w : S, w ∉ offCap xi delta → sign ((w : E) 2) = sign (xi 2)) ∧
      Tendsto (fun x : E => ∫ w in offCap xi delta, signedError xi x w ∂area)
        (nhdsWithin xi (Metric.ball 0 1)) (nhds 0) := by
  refine ⟨|xi 2| / 2, by positivity, ?_, signed_tail xi hxi _ (by positivity)⟩
  intro w hw
  exact sign_locality xi hz w (lt_of_not_ge hw)

end PoissonCapTail168

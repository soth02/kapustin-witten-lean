import Kernel161

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Pointwise

namespace PoissonReflection166
open PoissonC161

noncomputable def hUnit (x : E) : ℝ :=
  ∫ w : S, areaKernel x w * sign ((w : E) 2) ∂area

noncomputable def hScaled (a : ℝ) (c : E) (A : ℝ) (x : E) : ℝ :=
  A * hUnit ((1 / a) • (x - c))

theorem reflect_involutive : Function.Involutive reflect := by
  intro x
  ext i
  simp only [reflect_apply]
  split_ifs <;> simp

theorem reflect_norm (x : E) : ‖reflect x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, reflect_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp

noncomputable def sphereReflect (w : S) : S :=
  ⟨reflect w, by simpa only [Metric.mem_sphere, dist_zero_right, reflect_norm] using w.property⟩

theorem sphereReflect_involutive : Function.Involutive sphereReflect := by
  intro w
  apply Subtype.ext
  exact reflect_involutive w

theorem sign_abs_le (r : ℝ) : |sign r| ≤ 1 := by
  unfold sign
  split_ifs <;> norm_num

theorem sign_neg (r : ℝ) : sign (-r) = -sign r := by
  unfold sign
  split_ifs <;> norm_num <;> linarith

theorem kernel_continuous (x : E) (hx : ‖x‖ < 1) : Continuous (areaKernel x) := by
  have hn (w : S) : ‖x - (w : E)‖ ≠ 0 := by
    intro h
    have he : x = (w : E) := sub_eq_zero.mp (norm_eq_zero.mp h)
    have hw : ‖(w : E)‖ = 1 := by simpa using w.property
    rw [he, hw] at hx
    exact (lt_irrefl 1 hx)
  unfold areaKernel
  apply Continuous.div continuous_const
  · fun_prop
  · intro w
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero _ (hn w))

theorem signed_integrable (x : E) (hx : ‖x‖ < 1) :
    Integrable (fun w : S => areaKernel x w * sign ((w : E) 2)) area := by
  letI : IsFiniteMeasure area := inferInstanceAs (IsFiniteMeasure (volume : Measure E).toSphere)
  have hk : Integrable (areaKernel x) area :=
    (kernel_continuous x hx).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Measurable (fun w : S => (w : E) 2) :=
    ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val).measurable
  have hs : Measurable (fun w : S => sign ((w : E) 2)) := by
    unfold sign
    exact Measurable.ite (measurableSet_lt hc measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const hc) measurable_const measurable_const)
  simpa only [mul_comm] using hk.bdd_mul hs.aestronglyMeasurable
    ⟨1, fun w => by simpa only [Real.norm_eq_abs] using sign_abs_le ((w : E) 2)⟩

theorem reflect_add (x y : E) : reflect (x + y) = reflect x + reflect y := by
  ext i
  by_cases hi : i = 2 <;> simp [reflect_apply, hi, add_comm]

theorem reflect_smul (r : ℝ) (x : E) : reflect (r • x) = r • reflect x := by
  ext i
  by_cases hi : i = 2 <;> simp [reflect_apply, hi]

noncomputable def reflection : E ≃ₗᵢ[ℝ] E where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_involutive
  right_inv := reflect_involutive
  map_add' := reflect_add
  map_smul' := reflect_smul
  norm_map' := reflect_norm

noncomputable def sphereReflection : S ≃ₜ S where
  toFun := sphereReflect
  invFun := sphereReflect
  left_inv := sphereReflect_involutive
  right_inv := sphereReflect_involutive
  continuous_toFun := (reflection.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (reflection.continuous.comp continuous_subtype_val).subtype_mk _

theorem cone_preimage (s : Set S) :
    Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereReflect ⁻¹' s)) =
      reflect ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, y, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨r, hr, reflect w, ⟨sphereReflect w, hw, rfl⟩, (reflect_smul r w).symm⟩
  · rintro ⟨r, hr, y, ⟨w, hw, rfl⟩, he⟩
    refine ⟨r, hr, reflect w, ⟨sphereReflect w, ?_, rfl⟩, ?_⟩
    · change sphereReflect (sphereReflect w) ∈ s
      rwa [sphereReflect_involutive]
    · have he' := congrArg reflect he
      simpa only [reflect_smul, reflect_involutive x] using he'

theorem sphereReflect_measurePreserving : MeasurePreserving sphereReflect area area := by
  have hm : Measurable sphereReflect := sphereReflection.continuous.measurable
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hm hs]
  change (volume : Measure E).toSphere (sphereReflect ⁻¹' s) =
    (volume : Measure E).toSphere s
  rw [Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs, cone_preimage]
  congr 1
  exact reflection.measurePreserving.measure_preimage_emb
    reflection.toHomeomorph.measurableEmbedding _

theorem kernel_reflect (x : E) (w : S) :
    areaKernel (reflect x) (sphereReflect w) = areaKernel x w := by
  have hd : reflect x - reflect (w : E) = reflect (x - (w : E)) :=
    (map_sub reflection x (w : E)).symm
  simp only [areaKernel, sphereReflect, hd, reflect_norm]

theorem hUnit_odd (x : E) : hUnit (reflect x) = -hUnit x := by
  calc
    hUnit (reflect x) = ∫ w : S,
        areaKernel (reflect x) (sphereReflect w) * sign ((sphereReflect w : E) 2) ∂area :=
      (sphereReflect_measurePreserving.integral_comp
        sphereReflection.measurableEmbedding _).symm
    _ = ∫ w : S, -(areaKernel x w * sign ((w : E) 2)) ∂area := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun w => by
        simp only [kernel_reflect]
        simp [sphereReflect, reflect_apply, sign_neg]
    _ = -hUnit x := integral_neg _

theorem reflect_plane (x : E) (hx : x 2 = 0) : reflect x = x := by
  ext i
  by_cases hi : i = 2
  · subst i
    simp [reflect_apply, hx]
  · simp [reflect_apply, hi]

theorem hUnit_plane (x : E) (hx : x 2 = 0) : hUnit x = 0 := by
  have h := hUnit_odd x
  rw [reflect_plane x hx] at h
  linarith

theorem kernel_integrable (x : E) (hx : ‖x‖ < 1) : Integrable (areaKernel x) area := by
  letI : IsFiniteMeasure area := inferInstanceAs (IsFiniteMeasure (volume : Measure E).toSphere)
  exact (kernel_continuous x hx).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem upper_integrable (f : S → ℝ) (hf : Integrable f area) :
    Integrable (fun w : S => if 0 < (w : E) 2 then f w else 0) area := by
  have hc : Measurable (fun w : S => (w : E) 2) :=
    ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val).measurable
  exact hf.indicator (measurableSet_lt measurable_const hc)

theorem hemisphere_pairing (x : E) (hx : ‖x‖ < 1) :
    hUnit x = ∫ w : S,
      (if 0 < (w : E) 2 then areaKernel x w - areaKernel x (sphereReflect w) else 0) ∂area := by
  let f : S → ℝ := fun w => if 0 < (w : E) 2 then areaKernel x w else 0
  let g : S → ℝ := fun w => if 0 < (w : E) 2 then areaKernel x (sphereReflect w) else 0
  have hf : Integrable f area := upper_integrable _ (kernel_integrable x hx)
  have hg : Integrable g area := upper_integrable _
    ((sphereReflect_measurePreserving.integrable_comp_emb
      sphereReflection.measurableEmbedding).mpr (kernel_integrable x hx))
  have hgr : Integrable (fun w => g (sphereReflect w)) area :=
    (sphereReflect_measurePreserving.integrable_comp_emb
      sphereReflection.measurableEmbedding).mpr hg
  have hpoint (w : S) : areaKernel x w * sign ((w : E) 2) = f w - g (sphereReflect w) := by
    simp only [f, g, sphereReflect_involutive w]
    have hh : (sphereReflect w : E) 2 = -(w : E) 2 := by simp [sphereReflect, reflect_apply]
    rw [hh]
    unfold sign
    split_ifs <;> simp_all <;> linarith
  calc
    hUnit x = ∫ w, f w - g (sphereReflect w) ∂area :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = (∫ w, f w ∂area) - ∫ w, g (sphereReflect w) ∂area := integral_sub hf hgr
    _ = (∫ w, f w ∂area) - ∫ w, g w ∂area := by
      rw [sphereReflect_measurePreserving.integral_comp sphereReflection.measurableEmbedding g]
    _ = ∫ w, f w - g w ∂area := (integral_sub hf hg).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun w => by
        dsimp [f, g]
        split_ifs <;> simp

theorem norm_sq_coordinates (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i)), Fin.sum_univ_three]

theorem squared_distance_difference (x : E) (w : S) :
    ‖x - (sphereReflect w : E)‖ ^ 2 - ‖x - (w : E)‖ ^ 2 = 4 * x 2 * (w : E) 2 := by
  simp only [norm_sq_coordinates]
  simp [sphereReflect, reflect_apply]
  ring

end PoissonReflection166

import Input2AnnularWeightedRange904
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal
namespace Input2WholeBallAmbientPolar229

/-- Step 1 (886 PROOF 4.2): on the Euclidean unit sphere the translated polar point
`x_j = (if j = 0 then c else 0) + r * omega_j` has squared Euclidean radius
`(x 0 - c)^2 + x 1^2 + x 2^2 = r^2`. The Pi norm of `X3` is not used. -/
theorem polar_sq_radius (c r : ℝ) (omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (x : X3)
    (hx : x = fun j : Fin 3 => (if j = 0 then c else 0) + r * (omega : EuclideanSpace ℝ (Fin 3)) j) :
    (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r ^ 2 := by
  subst hx
  have hn : ‖(omega : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    exact norm_eq_of_mem_sphere omega
  have hs : (omega : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (omega : EuclideanSpace ℝ (Fin 3)) 1 ^ 2
      + (omega : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_eq (omega : EuclideanSpace ℝ (Fin 3))
    rw [hn, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    have h0 : 0 ≤ (omega : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (omega : EuclideanSpace ℝ (Fin 3)) 1 ^ 2
        + (omega : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by positivity
    have h2 := Real.sq_sqrt h0
    rw [← h] at h2
    linarith
  have e0 : (if (0 : Fin 3) = 0 then c else 0) = c := if_pos rfl
  have e1 : (if (1 : Fin 3) = 0 then c else 0) = 0 := if_neg (by decide)
  have e2 : (if (2 : Fin 3) = 0 then c else 0) = 0 := if_neg (by decide)
  show ((if (0 : Fin 3) = 0 then c else 0) + r * (omega : EuclideanSpace ℝ (Fin 3)) 0 - c) ^ 2
      + ((if (1 : Fin 3) = 0 then c else 0) + r * (omega : EuclideanSpace ℝ (Fin 3)) 1) ^ 2
      + ((if (2 : Fin 3) = 0 then c else 0) + r * (omega : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = r ^ 2
  rw [e0, e1, e2]
  linear_combination (r ^ 2) * hs

/-- Step 2 (886 PROOF 4.3): the real-radius polar point is jointly measurable on `ℝ × S²`. -/
theorem measurable_polar_point (c : ℝ) :
    Measurable (fun z : ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =>
      fun j : Fin 3 => (if j = 0 then c else 0) + z.1 * (z.2 : EuclideanSpace ℝ (Fin 3)) j) := by
  first
  | fun_prop
  | exact measurable_pi_lambda _ (fun j => measurable_const.add (measurable_fst.mul
      (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.measurable).comp
        (measurable_subtype_coe.comp measurable_snd))))

theorem whole_ball_polar_memLp_and_lintegral
    (c rho : ℝ) (hrho : 0 < rho) (u : Carrier muX) :
  let sigma : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
      {omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
  let Q : X3 → ℝ := fun x => (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2
  let B : Set X3 := {x | 0 < Q x ∧ Q x < rho ^ 2}
  let F : ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue :=
    fun z => if 0 < z.1 ∧ z.1 < rho then
      z.1 • ((u : X3 → CValue) (fun j : Fin 3 =>
        (if j = 0 then c else 0) + z.1 * (z.2 : EuclideanSpace ℝ (Fin 3)) j))
    else 0
  MemLp F 2 ((volume : Measure ℝ).prod sigma) ∧
    (∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) ∂((volume : Measure ℝ).prod sigma)) =
      ∫⁻ x in B, ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2) ∂muX := by
  intro sigma Q B F
  haveI hsig : IsFiniteMeasure sigma := by
    show IsFiniteMeasure ((((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
      {omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    infer_instance
  -- canonical representative and the spatial squared-norm density
  -- (CValue carries no MeasurableSpace instance at this pin: use strong measurability)
  have hu0s : StronglyMeasurable (u : X3 → CValue) := Lp.stronglyMeasurable u
  have hg : Measurable (fun x : X3 => ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2)) :=
    (hu0s.norm.measurable.pow_const 2).ennreal_ofReal
  have hQ : Measurable Q := by
    show Measurable (fun x : X3 => (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2)
    first
    | fun_prop
    | exact ((((measurable_pi_apply 0).sub_const c).pow_const 2).add
        ((measurable_pi_apply 1).pow_const 2)).add ((measurable_pi_apply 2).pow_const 2)
  have hB : MeasurableSet B := by
    show MeasurableSet ({x : X3 | 0 < Q x} ∩ {x : X3 | Q x < rho ^ 2})
    exact (measurableSet_lt measurable_const hQ).inter (measurableSet_lt hQ measurable_const)
  -- accepted 871 polar measure law
  have hP := Input2HalfSpacePolar209.halfSpace_polar_measure_preserving c
  -- joint measurability of the explicit F
  have hF : StronglyMeasurable F := by
    show StronglyMeasurable (fun z : ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =>
      if 0 < z.1 ∧ z.1 < rho then
        z.1 • ((u : X3 → CValue) (fun j : Fin 3 =>
          (if j = 0 then c else 0) + z.1 * (z.2 : EuclideanSpace ℝ (Fin 3)) j))
      else 0)
    refine StronglyMeasurable.ite ?_ ?_ stronglyMeasurable_const
    · show MeasurableSet
        ({z : ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) | 0 < z.1} ∩
          {z : ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) | z.1 < rho})
      exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)
    · exact measurable_fst.stronglyMeasurable.smul
        (hu0s.comp_measurable (measurable_polar_point c))
  have hG : Measurable (fun z : ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =>
      ENNReal.ofReal (‖F z‖ ^ 2)) :=
    (hF.norm.measurable.pow_const 2).ennreal_ofReal
  -- exterior zero: no mass at nonpositive radius
  have hsupp : ∀ omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (fun r : ℝ => ENNReal.ofReal (‖F (r, omega)‖ ^ 2)).support ⊆ Ioi 0 := by
    intro omega r hr
    rw [Function.mem_support] at hr
    show 0 < r
    rcases le_or_lt r 0 with hle | hpos
    · exfalso
      apply hr
      have hF0 : F (r, omega) = 0 :=
        if_neg (fun h' : 0 < r ∧ r < rho => absurd h'.1 (not_lt.mpr hle))
      show ENNReal.ofReal (‖F (r, omega)‖ ^ 2) = 0
      rw [hF0]
      simp
    · exact hpos
  -- pointwise identity on the positive ray (sphere identity and R^2 density)
  have hpt : ∀ (omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (r : ℝ), 0 < r →
      ENNReal.ofReal (‖F (r, omega)‖ ^ 2) =
        ENNReal.ofReal (r ^ 2) *
          B.indicator (fun x : X3 => ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2))
            (fun j : Fin 3 => (if j = 0 then c else 0) + r * (omega : EuclideanSpace ℝ (Fin 3)) j) := by
    intro omega r hr
    have hF1 : F (r, omega) = if 0 < r ∧ r < rho then
        r • (u : X3 → CValue) (fun j : Fin 3 =>
          (if j = 0 then c else 0) + r * (omega : EuclideanSpace ℝ (Fin 3)) j) else 0 := rfl
    rw [hF1]
    generalize hx : (fun j : Fin 3 =>
      (if j = 0 then c else 0) + r * (omega : EuclideanSpace ℝ (Fin 3)) j) = x
    have hQx : Q x = r ^ 2 := polar_sq_radius c r omega x hx.symm
    by_cases h : r < rho
    · have hmem : x ∈ B := by
        show 0 < Q x ∧ Q x < rho ^ 2
        rw [hQx]
        exact ⟨pow_pos hr 2, by nlinarith⟩
      rw [if_pos (And.intro hr h), Set.indicator_of_mem hmem, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mul_pow, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ 2)]
    · have hnmem : x ∉ B := by
        intro hm
        have hm' : 0 < Q x ∧ Q x < rho ^ 2 := hm
        rw [hQx] at hm'
        nlinarith [hm'.2]
      rw [if_neg (fun h' : 0 < r ∧ r < rho => h h'.2), Set.indicator_of_not_mem hnmem]
      simp
  have hdens : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ 2)) :=
    (measurable_subtype_coe.pow_const 2).ennreal_ofReal
  have hmeasI : ∀ omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Measurable (fun r : Ioi (0 : ℝ) =>
        B.indicator (fun x : X3 => ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2))
          (fun j : Fin 3 => (if j = 0 then c else 0) +
            (r : ℝ) * (omega : EuclideanSpace ℝ (Fin 3)) j)) :=
    fun omega => (hg.indicator hB).comp (hP.measurable.comp measurable_prodMk_left)
  -- radial identity for each fixed direction
  have hinner : ∀ omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∫⁻ r, ENNReal.ofReal (‖F (r, omega)‖ ^ 2) ∂(volume : Measure ℝ) =
        ∫⁻ r, B.indicator (fun x : X3 => ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2))
          (fun j : Fin 3 => (if j = 0 then c else 0) +
            (r : ℝ) * (omega : EuclideanSpace ℝ (Fin 3)) j) ∂(Measure.volumeIoiPow 2) := by
    intro omega
    calc ∫⁻ r, ENNReal.ofReal (‖F (r, omega)‖ ^ 2) ∂(volume : Measure ℝ)
        = ∫⁻ r in Ioi 0, ENNReal.ofReal (‖F (r, omega)‖ ^ 2) :=
          (setLIntegral_eq_of_support_subset (hsupp omega)).symm
      _ = ∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ 2) *
            B.indicator (fun x : X3 => ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2))
              (fun j : Fin 3 => (if j = 0 then c else 0) +
                r * (omega : EuclideanSpace ℝ (Fin 3)) j) :=
          setLIntegral_congr_fun measurableSet_Ioi (ae_of_all _ fun r hr => hpt omega r hr)
      _ = ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((r : ℝ) ^ 2) *
            B.indicator (fun x : X3 => ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2))
              (fun j : Fin 3 => (if j = 0 then c else 0) +
                (r : ℝ) * (omega : EuclideanSpace ℝ (Fin 3)) j)
            ∂(Measure.comap Subtype.val (volume : Measure ℝ)) :=
          (lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => ENNReal.ofReal (r ^ 2) *
            B.indicator (fun x : X3 => ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2))
              (fun j : Fin 3 => (if j = 0 then c else 0) +
                r * (omega : EuclideanSpace ℝ (Fin 3)) j))).symm
      _ = ∫⁻ r, B.indicator (fun x : X3 => ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2))
            (fun j : Fin 3 => (if j = 0 then c else 0) +
              (r : ℝ) * (omega : EuclideanSpace ℝ (Fin 3)) j) ∂(Measure.volumeIoiPow 2) :=
          (lintegral_withDensity_eq_lintegral_mul _ hdens (hmeasI omega)).symm
  -- the exact extended identity
  have hmain : ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) ∂((volume : Measure ℝ).prod sigma) =
      ∫⁻ x in B, ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2) ∂muX := by
    calc ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) ∂((volume : Measure ℝ).prod sigma)
        = ∫⁻ z, ENNReal.ofReal (‖F z.swap‖ ^ 2) ∂(sigma.prod (volume : Measure ℝ)) :=
          (lintegral_prod_swap (fun z => ENNReal.ofReal (‖F z‖ ^ 2))).symm
      _ = ∫⁻ omega, ∫⁻ r, ENNReal.ofReal (‖F (r, omega)‖ ^ 2) ∂(volume : Measure ℝ) ∂sigma :=
          lintegral_prod _ (hG.comp measurable_swap).aemeasurable
      _ = ∫⁻ omega, ∫⁻ r, B.indicator (fun x : X3 => ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2))
            (fun j : Fin 3 => (if j = 0 then c else 0) +
              (r : ℝ) * (omega : EuclideanSpace ℝ (Fin 3)) j) ∂(Measure.volumeIoiPow 2) ∂sigma :=
          lintegral_congr hinner
      _ = ∫⁻ p, B.indicator (fun x : X3 => ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2))
            (fun j : Fin 3 => (if j = 0 then c else 0) +
              ((p.2 : Ioi (0 : ℝ)) : ℝ) * (p.1 : EuclideanSpace ℝ (Fin 3)) j)
            ∂(sigma.prod (Measure.volumeIoiPow 2)) :=
          (lintegral_prod _ ((hg.indicator hB).comp hP.measurable).aemeasurable).symm
      _ = ∫⁻ x, B.indicator (fun x : X3 => ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2)) x ∂muX :=
          hP.lintegral_comp (hg.indicator hB)
      _ = ∫⁻ x in B, ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2) ∂muX :=
          lintegral_indicator hB _
  -- ambient finiteness, then MemLp
  have hfinU : ∫⁻ x, ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2) ∂muX < ∞ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp
      (Lp.memLp u)).lintegral_lt_top
  have hfinB : ∫⁻ x in B, ENNReal.ofReal (‖(u : X3 → CValue) x‖ ^ 2) ∂muX < ∞ :=
    lt_of_le_of_lt (setLIntegral_le_lintegral B _) hfinU
  refine ⟨?_, hmain⟩
  rw [memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable]
  refine ⟨(hF.norm.measurable.pow_const 2).aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => sq_nonneg _)).mpr
    (lt_of_eq_of_lt hmain hfinB)

end Input2WholeBallAmbientPolar229

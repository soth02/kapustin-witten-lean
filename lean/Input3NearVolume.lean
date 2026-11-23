import Input3NearPolar
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel
set_option autoImplicit false
namespace Input3NearVolume

noncomputable def profile (p : Point) (f : ℝ → ℝ) (q : Point) : ℝ :=
  (p 3 ^ 3)⁻¹ * f (rT p q / p 3)

theorem unweighted (p : Point) (y : ℝ) (f : ℝ → ℝ)
    (hm : Measurable f) (hn : ∀ t, 0 ≤ f t)
    (hi : Integrable (fun z : E => f (‖z‖/y))) :
    IntegrableOn (fun q => f (rT p q / y)) sourceCell ∧
    (∫ q in sourceCell, f (rT p q / y)) ≤ ∫ z : E, f (‖z‖/y) := by
  let g (v : Point) := f (‖asEuclidean v‖/y)
  have hi' : Integrable g := (asEuclidean_preserving.integrable_comp hi.1).mpr hi
  have hg : Measurable g := hm.comp ((measurable_norm.comp asEuclidean.measurable).div_const y)
  let μ := volume.restrict (univ.pi sourceSide)
  let ν := volume.restrict (univ.pi targetSide)
  have hp : MeasurePreserving (wrapped p) μ ν := wrapped_preserving p
  have hl : volume.restrict sourceCell ≤ μ := Measure.restrict_mono_set _ source_subset
  have hc : Integrable (g ∘ wrapped p) μ := (hp.integrable_comp hg.aestronglyMeasurable).mpr hi'.integrableOn
  have he (q : Point) : f (rT p q/y) = g (wrapped p q) := congrArg (fun t : ℝ => f (t/y)) (radius_norm p q)
  simp only [he]
  refine ⟨hc.mono_measure hl,?_⟩
  calc
    _ ≤ ∫ q, g (wrapped p q) ∂μ := integral_mono_measure hl (.of_forall (fun _ => hn _)) hc
    _ = ∫ v, g v ∂ν := by
      rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable]
    _ ≤ ∫ v, g v := integral_mono_measure Measure.restrict_le_self (.of_forall (fun _ => hn _)) hi'
    _ = _ := asEuclidean_preserving.integral_comp' (fun z : E => f (‖z‖/y))

/-- The output height may approach either boundary. The source cell includes the original upper clip
and its unnormalized inverse-height density. The Euclidean shell coefficient is at most 32. -/
theorem uniform (p : Point) (hy : 0 < p 3) (f : ℝ → ℝ)
    (hm : Measurable f) (hn : ∀ t, 0 ≤ f t) (hs : ∀ t, 3/64 < t → f t = 0)
    (hi : Integrable (fun z : E => f ‖z‖)) :
    Integrable (profile p f) sourceMeasure ∧
      (∫ q, profile p f q ∂sourceMeasure) ≤ 32 * ∫ t in Ioi (0:ℝ), t^3 * f t := by
  let y := p 3
  let c := ((1-3/64)*y)⁻¹ * (y^3)⁻¹
  let H (q : Point) := f (rT p q/y)
  let w (q : Point) := ENNReal.ofReal (q 3)⁻¹
  have hpos : 0 < y := hy
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (measurable_pi_apply (3:Fin 4)).inv
  have hfin : ∀ᵐ q ∂volume.restrict sourceCell, w q < ⊤ := .of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hH : Measurable H := hm.comp ((Input3SourceCutoffs.measurable_radius p).div_const y)
  have hprof : Measurable (profile p f) := measurable_const.mul hH
  obtain ⟨hi',hscaled⟩ := radial_scaled f hpos hi
  obtain ⟨hu,hvol⟩ := unweighted p y f hm hn hi'
  have hdom (q : Point) : (w q).toReal • profile p f q ≤ c * H q := by
    simp only [smul_eq_mul,profile]
    change (w q).toReal * ((y ^ 3)⁻¹ * H q) ≤ c * H q
    by_cases ht : 3/64 < rT p q/y
    · simp [H,hs _ ht]
    have hrs := (div_le_iff₀ hpos).mp (le_of_not_gt ht)
    have hheight := (le_abs_self (p 3-q 3)).trans (height_le_radius p q)
    have hq : (1-3/64)*y ≤ q 3 := by change y - q 3 ≤ _ at hheight; linarith
    have hc0 : 0 < (1-3/64)*y := by positivity
    have hwi : (w q).toReal ≤ ((1-3/64)*y)⁻¹ := by
      rw [show (w q).toReal = (q 3)⁻¹ from ENNReal.toReal_ofReal (inv_nonneg.mpr (hc0.le.trans hq))]
      exact inv_anti₀ hc0 hq
    calc
      _ ≤ ((1-3/64)*y)⁻¹ * ((y^3)⁻¹ * H q) := mul_le_mul_of_nonneg_right hwi (mul_nonneg (by positivity) (hn _))
      _ = _ := (mul_assoc _ _ _).symm
  have hnon (q : Point) : 0 ≤ (w q).toReal • profile p f q :=
    mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity) (hn _))
  have hj : Integrable (fun q => (w q).toReal • profile p f q) (volume.restrict sourceCell) := by
    apply (hu.const_mul c).mono' ((ENNReal.measurable_toReal.comp hw).aestronglyMeasurable.smul hprof.aestronglyMeasurable)
    exact .of_forall (fun q => by change ‖(w q).toReal • profile p f q‖ ≤ c * H q; rw [Real.norm_eq_abs,abs_of_nonneg (hnon q)]; exact hdom q)
  refine ⟨(integrable_withDensity_iff_integrable_smul' hw hfin).mpr hj,?_⟩
  unfold sourceMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hw hfin]
  calc
    _ ≤ ∫ q in sourceCell, c * H q := integral_mono hj (hu.const_mul c) hdom
    _ = c * ∫ q in sourceCell, H q := integral_const_mul _ _
    _ ≤ c * (∫ z : E, f (‖z‖/y)) := mul_le_mul_of_nonneg_left hvol hc
    _ = (2*Real.pi^2/(1-3/64)) * ∫ t in Ioi (0:ℝ), t^3*f t := by
      rw [hscaled]; dsimp [c]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right shell_coefficient
      (integral_nonneg_of_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact mul_nonneg (pow_nonneg ht.le _) (hn _)))

end Input3NearVolume

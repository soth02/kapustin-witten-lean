import CCorePolarSupport

/-! # Completion item 1 — real cone Fubini and term integrability

The 008 capstone gives `ofReal (real physical integral) = nested lintegrals`.  Here
the cone side is shown genuinely integrable, and the **literal nested real
equality** is proved.  Integrability is derived; no hypothesis is added to the
`SliceCore` consumer.
-/

noncomputable section
set_option maxHeartbeats 4000000

namespace KWConeFubini

open MeasureTheory Measure Set Metric Finset
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWPhysPolar KWPhysDeriv KWPhysConeEnergy KWCSliceJets KWRegularityImports
open KWCorePolarSupport
open scoped ContDiff ENNReal

variable {v : SliceCorrection}

/-- The angular measure is finite, so every product construction below is
`SFinite`. -/
instance toSphere_isFinite : IsFiniteMeasure ((volume : Measure E3).toSphere) := by
  constructor
  rw [Measure.toSphere_apply_univ]
  exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top

/-! ## Continuity of the transported density -/

theorem coordDeriv_continuous {f : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (i : Fin 3) : Continuous (fun z => spatialCoordDeriv f z i) := by
  rw [spatial_coord_eq_fderiv f hf i]
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem polarR_continuous : Continuous (fun p : ℝ × sphere (0 : E3) 1 => polarR p.1 p.2) := by
  refine continuous_pi (fun i => ?_)
  have h2 : Continuous fun p : ℝ × sphere (0 : E3) 1 => ((p.2 : E3) i) :=
    ((continuous_apply i).comp continuous_subtype_val).comp continuous_snd
  simpa [polarR_smul_apply] using continuous_fst.mul h2

/-- The cone density in coordinates, from the Gate B displays. -/
theorem coneDensity_coords (hv : SliceCore v) (r : ℝ) (u : sphere (0 : E3) 1) :
    coneDensity v r u
      = ∑ s : Slot,
          (r ^ 2 * (∑ i : Fin 3, (u : E3) i
              * spatialCoordDeriv (fun q => sliceCoefficient v q s) (polarR r u) i) ^ 2
            + (∑ j : Fin 3, (r * (spatialCoordDeriv (fun q => sliceCoefficient v q s) (polarR r u) j
                - (u : E3) j * ∑ i : Fin 3, (u : E3) i
                    * spatialCoordDeriv (fun q => sliceCoefficient v q s) (polarR r u) i)) ^ 2)
            + (sliceCoefficient v (polarR r u) s / (u : E3) 2) ^ 2) := by
  unfold coneDensity
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have hf : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => sliceCoefficient v q s) :=
    (sliceCoefficient_core v hv s).1
  have hr := radialDeriv_eq hf u r
  have ha : ∀ j : Fin 3, angularDeriv (fun q => sliceCoefficient v q s) u r j
      = r * (spatialCoordDeriv (fun q => sliceCoefficient v q s) (polarR r u) j
          - (u : E3) j * ∑ i : Fin 3, (u : E3) i
              * spatialCoordDeriv (fun q => sliceCoefficient v q s) (polarR r u) i) :=
    fun j => angularDeriv_eq hf u r j
  simp only [hr, ha]


/-- The polar map is measurable on the product, built from components so that no
Borel instance on the product space is required. -/
theorem polarR_prod_measurable :
    Measurable (fun p : ℝ × sphere (0 : E3) 1 => polarR p.1 p.2) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  have hcoord : Measurable (fun p : ℝ × sphere (0 : E3) 1 => ((p.2 : E3) i)) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd)
  simpa [polarR_smul_apply] using measurable_fst.mul hcoord

/-- The cone density is measurable on the product.  Division is measurable
everywhere, so no restriction away from the equator is needed for this step. -/
theorem coneDensity_measurable (hv : SliceCore v) :
    Measurable (fun p : ℝ × sphere (0 : E3) 1 => coneDensity v p.1 p.2) := by
  have hcoord : ∀ i : Fin 3, Measurable
      (fun p : ℝ × sphere (0 : E3) 1 => ((p.2 : E3) i)) :=
    fun i => (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd)
  have key : ∀ s : Slot, Measurable (fun p : ℝ × sphere (0 : E3) 1 =>
      (p.1 ^ 2 * (∑ i : Fin 3, (p.2 : E3) i
          * spatialCoordDeriv (fun q => sliceCoefficient v q s) (polarR p.1 p.2) i) ^ 2
        + (∑ j : Fin 3, (p.1 * (spatialCoordDeriv
            (fun q => sliceCoefficient v q s) (polarR p.1 p.2) j
            - (p.2 : E3) j * ∑ i : Fin 3, (p.2 : E3) i
                * spatialCoordDeriv (fun q => sliceCoefficient v q s) (polarR p.1 p.2) i)) ^ 2)
        + (sliceCoefficient v (polarR p.1 p.2) s / (p.2 : E3) 2) ^ 2)) := by
    intro s
    have hf : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => sliceCoefficient v q s) :=
      (sliceCoefficient_core v hv s).1
    have hD : ∀ i : Fin 3, Measurable
        (fun p : ℝ × sphere (0 : E3) 1 =>
          spatialCoordDeriv (fun q => sliceCoefficient v q s) (polarR p.1 p.2) i) :=
      fun i => (coordDeriv_continuous hf i).measurable.comp polarR_prod_measurable
    have hrad : Measurable (fun p : ℝ × sphere (0 : E3) 1 =>
        ∑ i : Fin 3, (p.2 : E3) i * spatialCoordDeriv
          (fun q => sliceCoefficient v q s) (polarR p.1 p.2) i) :=
      Finset.measurable_sum _ (fun i _ => (hcoord i).mul (hD i))
    have hval : Measurable (fun p : ℝ × sphere (0 : E3) 1 =>
        sliceCoefficient v (polarR p.1 p.2) s) :=
      hf.continuous.measurable.comp polarR_prod_measurable
    exact (((measurable_fst.pow_const 2).mul (hrad.pow_const 2)).add
      (Finset.measurable_sum _ (fun j _ =>
        ((measurable_fst.mul ((hD j).sub ((hcoord j).mul hrad))).pow_const 2)))).add
      ((hval.div (hcoord 2)).pow_const 2)
  have heq : (fun p : ℝ × sphere (0 : E3) 1 => coneDensity v p.1 p.2)
      = fun p : ℝ × sphere (0 : E3) 1 => ∑ s : Slot,
          (p.1 ^ 2 * (∑ i : Fin 3, (p.2 : E3) i
              * spatialCoordDeriv (fun q => sliceCoefficient v q s) (polarR p.1 p.2) i) ^ 2
            + (∑ j : Fin 3, (p.1 * (spatialCoordDeriv
                (fun q => sliceCoefficient v q s) (polarR p.1 p.2) j
                - (p.2 : E3) j * ∑ i : Fin 3, (p.2 : E3) i
                    * spatialCoordDeriv (fun q => sliceCoefficient v q s) (polarR p.1 p.2) i)) ^ 2)
            + (sliceCoefficient v (polarR p.1 p.2) s / (p.2 : E3) 2) ^ 2) :=
    funext (fun p => coneDensity_coords hv p.1 p.2)
  rw [heq]
  exact Finset.measurable_sum _ (fun s _ => key s)

/-! ## Integrability on the product -/

/-- The product carrier used throughout.  A plain `def`, not an `abbrev`: keeping
the product measure opaque stops the unifier from unfolding it during every
integrability step. -/
def coneProd : Measure (ℝ × sphere (0 : E3) 1) :=
  (volume.restrict (Ioi (0:ℝ))).prod ((volume : Measure E3).toSphere.restrict Splus)

/-- The nested lintegral of 008 is the product lintegral. -/
theorem lintegral_cone_prod (hv : SliceCore v) :
    ∫⁻ p, ENNReal.ofReal (coneDensity v p.1 p.2) ∂coneProd
      = ∫⁻ r in Ioi (0:ℝ), ∫⁻ u in Splus, ENNReal.ofReal (coneDensity v r u)
          ∂(volume : Measure E3).toSphere := by
  unfold coneProd
  exact lintegral_prod _ (coneDensity_measurable hv).ennreal_ofReal.aemeasurable

/-- **Item 1 (a).**  The cone density is genuinely integrable on the product.
Finiteness is inherited from the submitted 008 capstone, not assumed. -/
theorem coneDensity_integrable (hv : SliceCore v) :
    Integrable (fun p : ℝ × sphere (0 : E3) 1 => coneDensity v p.1 p.2) coneProd := by
  have hfin : ∫⁻ p, ENNReal.ofReal (coneDensity v p.1 p.2) ∂coneProd < ⊤ := by
    rw [lintegral_cone_prod hv, ← integral_cone_energy hv]
    exact ENNReal.ofReal_lt_top
  have heq : ∀ p : ℝ × sphere (0 : E3) 1,
      ‖coneDensity v p.1 p.2‖ₑ = ENNReal.ofReal (coneDensity v p.1 p.2) := by
    intro p
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (coneDensity_nonneg v p.1 p.2)]
  refine ⟨(coneDensity_measurable hv).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr ?_⟩
  rw [lintegral_congr heq]
  exact hfin

/-- **Item 1 (b).**  Each of the three nonnegative terms is separately integrable,
by domination against the cone density.  This is what lets the real energy be
split without adding hypotheses. -/
theorem term_integrable (hv : SliceCore v)
    (g : ℝ → sphere (0 : E3) 1 → ℝ)
    (hg : Measurable (fun p : ℝ × sphere (0 : E3) 1 => g p.1 p.2))
    (h0 : ∀ r u, 0 ≤ g r u) (hle : ∀ r u, g r u ≤ coneDensity v r u) :
    Integrable (fun p : ℝ × sphere (0 : E3) 1 => g p.1 p.2) coneProd := by
  refine Integrable.mono' (coneDensity_integrable hv) hg.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 p.1 p.2)]
  exact hle p.1 p.2

/-! ## Item 1 (c) — the literal nested real equality -/

theorem integral_cone_prod_eq (hv : SliceCore v) :
    ∫ p, coneDensity v p.1 p.2 ∂coneProd = ∫ z, spatialDensity v z ∂spatialMeasure := by
  have h1 : ENNReal.ofReal (∫ p, coneDensity v p.1 p.2 ∂coneProd)
      = ∫⁻ p, ENNReal.ofReal (coneDensity v p.1 p.2) ∂coneProd :=
    ofReal_integral_eq_lintegral_ofReal (coneDensity_integrable hv)
      (Filter.Eventually.of_forall (fun p => coneDensity_nonneg v p.1 p.2))
  rw [lintegral_cone_prod hv, ← integral_cone_energy hv] at h1
  have hA : 0 ≤ ∫ p, coneDensity v p.1 p.2 ∂coneProd :=
    integral_nonneg (fun p => coneDensity_nonneg v p.1 p.2)
  have hB : 0 ≤ ∫ z, spatialDensity v z ∂spatialMeasure :=
    integral_nonneg (spatialDensity_nonneg v)
  exact (ENNReal.ofReal_eq_ofReal_iff hA hB).mp h1

/-- **Item 1 — the real cone Fubini identity.**  Both sides are Bochner integrals;
no hypothesis beyond `SliceCore v` is consumed. -/
theorem integral_cone_energy_real (hv : SliceCore v) :
    ∫ z, spatialDensity v z ∂spatialMeasure
      = ∫ r in Ioi (0:ℝ), ∫ u in Splus, coneDensity v r u
          ∂(volume : Measure E3).toSphere := by
  rw [← integral_cone_prod_eq hv]
  unfold coneProd
  exact integral_prod _ (coneDensity_integrable hv)

end KWConeFubini
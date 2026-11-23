import CPhysDeriv

/-! # Gate C — the exact physical-core consumer

The identity is derived **for every existing `SliceCore v`**.  It assumes neither
the energy equality, nor a polar formula, nor derivative identities, nor
integrability: each is supplied by Gate A, Gate B, or the accepted slice-core
lemmas.
-/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWPhysConeEnergy

open MeasureTheory Measure Set Metric Finset
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWPhysPolar KWPhysDeriv KWCSliceJets KWRegularityImports
open scoped ContDiff ENNReal

variable {v : SliceCorrection}

/-! ## C.1 — the existing density, written over the 24 slots -/

/-- The literal `spatialDensity` of 062, reindexed over the frozen slot order.
Both sides are the same expression; nothing is redefined. -/
theorem spatialDensity_slots (v : SliceCorrection) (z : SpatialPoint) :
    spatialDensity v z
      = ∑ s : Slot,
          ((∑ axis : Fin 3, (spatialCoordDeriv (fun q => sliceCoefficient v q s) z axis) ^ 2)
            + (sliceCoefficient v z s / z 2) ^ 2) := by
  rw [← sliceEnergyJet_norm_sq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have h1 : ∀ axis : Fin 3, (sliceEnergyJet v z (axis.succ, s)) ^ 2
      = (spatialCoordDeriv (fun q => sliceCoefficient v q s) z axis) ^ 2 := by
    intro axis; rw [sliceEnergyJet_derivative]
  rw [Fin.sum_univ_succ, sliceEnergyJet_hardy,
    Finset.sum_congr rfl (fun axis (_ : axis ∈ Finset.univ) => h1 axis)]
  ring

/-! ## C.2 — the transported density -/

/-- The cone-side density: radial energy with its `r²` weight, the tangential
gradient sum, and the height Hardy term with its **angular** denominator. -/
def coneDensity (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) : ℝ :=
  ∑ s : Slot,
    (r ^ 2 * (radialDeriv (fun q => sliceCoefficient v q s) u r) ^ 2
      + (∑ j : Fin 3, (angularDeriv (fun q => sliceCoefficient v q s) u r j) ^ 2)
      + (sliceCoefficient v (polarR r u) s / (u : E3) 2) ^ 2)

theorem coneDensity_nonneg (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    0 ≤ coneDensity v r u := by
  unfold coneDensity
  positivity

/-- **C.2 — the pointwise transport.**  For a genuine core, the `r²`-weighted
physical density at `r·ω` is exactly the cone density.  Gate B supplies the
derivative split; the `r²` on the Hardy term cancels against the height. -/
theorem density_polar_pointwise (hv : SliceCore v) {r : ℝ} (hr : 0 < r)
    (u : sphere (0 : E3) 1) :
    r ^ 2 * spatialDensity v (polarR r u) = coneDensity v r u := by
  rw [spatialDensity_slots, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have hf : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => sliceCoefficient v q s) :=
    (sliceCoefficient_core v hv s).1
  have hpy := radial_tangential_pythagoras hf u r
  have hh := hardy_height (fun q => sliceCoefficient v q s) u hr
  rw [mul_add, hpy, hh]

/-! ## C.3 — the integrated identity -/

theorem spatialDensity_measurable (hv : SliceCore v) : Measurable (spatialDensity v) := by
  have hc : Continuous fun z => ‖sliceEnergyJet v z‖ ^ 2 :=
    (sliceEnergyJet_continuous v hv).norm.pow 2
  have : Continuous (spatialDensity v) := by
    simpa [funext fun z => sliceEnergyJet_norm_sq v z] using hc
  exact this.measurable

/-- **Gate C capstone (nonnegative form).**

    ∫_{spatialH} spatialDensity v
      = ∫_{r>0} ∫_{Splus} [ r² Σ_s |∂r w_s|² + Σ_s Σ_j |DΩ w_s[e_j]|² + Σ_s |w_s/ω₂|² ]

for **every** `SliceCore v`, with `spatialMeasure` and `spatialDensity` the
existing 061/062 objects and the angular measure the actual `volume.toSphere`. -/
theorem lintegral_cone_energy (hv : SliceCore v) :
    ∫⁻ z, ENNReal.ofReal (spatialDensity v z) ∂spatialMeasure
      = ∫⁻ r in Ioi (0:ℝ), ∫⁻ u in Splus, ENNReal.ofReal (coneDensity v r u)
          ∂(volume : Measure E3).toSphere := by
  rw [lintegral_spatialMeasure_polar _ ((spatialDensity_measurable hv).ennreal_ofReal)]
  refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (Filter.Eventually.of_forall (fun r hr => ?_)))
  have hr0 : (0:ℝ) < r := hr
  show ENNReal.ofReal (r ^ 2) *
      (∫⁻ u in Splus, ENNReal.ofReal (spatialDensity v (polarR r u))
        ∂(volume : Measure E3).toSphere)
    = ∫⁻ u in Splus, ENNReal.ofReal (coneDensity v r u) ∂(volume : Measure E3).toSphere
  rw [← lintegral_const_mul' _ _ (by simp : ENNReal.ofReal (r ^ 2) ≠ ⊤)]
  refine lintegral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  show ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (spatialDensity v (polarR r u))
      = ENNReal.ofReal (coneDensity v r u)
  rw [← ENNReal.ofReal_mul (by positivity), density_polar_pointwise hv hr0 u]

/-! ## C.4 — the real-integral form, from the accepted core integrability -/

theorem spatialDensity_integrable (hv : SliceCore v) :
    Integrable (spatialDensity v) spatialMeasure := by
  have h := sliceEnergyJet_memLp v hv
  have hi := (memLp_two_iff_integrable_sq_norm h.1).mp h
  simpa [funext fun z => sliceEnergyJet_norm_sq v z] using hi

/-- **Gate C capstone (real form).**  The same identity for the Bochner integral,
with finiteness derived from the accepted core `L²` membership rather than assumed. -/
theorem integral_cone_energy (hv : SliceCore v) :
    ENNReal.ofReal (∫ z, spatialDensity v z ∂spatialMeasure)
      = ∫⁻ r in Ioi (0:ℝ), ∫⁻ u in Splus, ENNReal.ofReal (coneDensity v r u)
          ∂(volume : Measure E3).toSphere := by
  rw [← lintegral_cone_energy hv]
  rw [← ofReal_integral_eq_lintegral_ofReal (spatialDensity_integrable hv)
    (Filter.Eventually.of_forall (spatialDensity_nonneg v))]

end KWPhysConeEnergy

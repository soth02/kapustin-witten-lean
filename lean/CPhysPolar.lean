import A3SliceEnergy
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # Gate A — the physical polar measure formula

The physical carrier `SpatialPoint = Fin 3 → ℝ` carries the **supremum** norm, so
its norm-one set is not the Euclidean sphere.  Everything is therefore transported
through the volume-preserving coordinate equivalence to `EuclideanSpace ℝ (Fin 3)`
first, and the sphere and radius are taken there.

The radial density is `r ^ 2`, which is `Module.finrank ℝ E3 - 1`, read off the
instantiated theorem rather than from prose.  No normalisation factor is inserted:
the angular measure is exactly `volume.toSphere` from the Haar construction, and
its total mass is never evaluated.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace KWPhysPolar

open MeasureTheory Measure Set Metric
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open scoped ENNReal

/-- The Euclidean model of the physical spatial carrier. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinates: the identity on components, from the Euclidean model to the
physical carrier.  This is the map whose volume transport is proved, not assumed. -/
def coords (x : E3) : SpatialPoint := (WithLp.equiv 2 (Fin 3 → ℝ)) x

@[simp] theorem coords_apply (x : E3) (i : Fin 3) : coords x i = x i := rfl

theorem coords_measurePreserving :
    MeasurePreserving coords (volume : Measure E3) (volume : Measure SpatialPoint) :=
  PiLp.volume_preserving_equiv (ι := Fin 3)

theorem coords_smul (r : ℝ) (x : E3) (i : Fin 3) : coords (r • x) i = r * x i := rfl

/-! ## The upper half sphere and the polar map -/

/-- The Euclidean upper half-space, the preimage of the physical one. -/
def H3 : Set E3 := {x | 0 < x 2}

theorem coords_preimage_spatialH : coords ⁻¹' spatialH = H3 := rfl

/-- The unit sphere directions with positive height. -/
def Splus : Set (sphere (0 : E3) 1) := {ω | 0 < (ω : E3) 2}

theorem measurableSet_Splus : MeasurableSet Splus := by
  have : Continuous fun ω : sphere (0 : E3) 1 => (ω : E3) 2 :=
    (continuous_apply 2).comp continuous_subtype_val
  simpa [Splus] using (measurableSet_lt measurable_const this.measurable)

/-- The polar map onto the physical carrier: `(ω, r) ↦ coordinates of r • ω`. -/
def polar (p : sphere (0 : E3) 1 × Ioi (0 : ℝ)) : SpatialPoint :=
  coords ((p.2 : ℝ) • (p.1 : E3))

/-- **A.1 — the height identity.** -/
@[simp] theorem polar_height (p : sphere (0 : E3) 1 × Ioi (0 : ℝ)) :
    polar p 2 = (p.2 : ℝ) * (p.1 : E3) 2 := rfl

theorem polar_height_pos {p : sphere (0 : E3) 1 × Ioi (0 : ℝ)} (h : p.1 ∈ Splus) :
    0 < polar p 2 := by
  rw [polar_height]
  exact mul_pos p.2.2 h

/-- The polar map hits the physical half-space exactly on `Splus`; positivity of the
radius means the origin never occurs. -/
theorem polar_mem_spatialH_iff (p : sphere (0 : E3) 1 × Ioi (0 : ℝ)) :
    polar p ∈ spatialH ↔ p.1 ∈ Splus := by
  constructor
  · intro h
    have hr : (0:ℝ) < (p.2 : ℝ) := p.2.2
    have hm : 0 < (p.2 : ℝ) * (p.1 : E3) 2 := h
    show 0 < (p.1 : E3) 2
    nlinarith [hm, hr]
  · exact fun h => polar_height_pos h

/-! ## A.2 — the measure transport -/

/-- Inclusion of the nonzero points is measure preserving onto the ambient volume,
because the origin is a null set. -/
theorem val_measurePreserving :
    MeasurePreserving (Subtype.val : ({0}ᶜ : Set E3) → E3)
      ((volume : Measure E3).comap Subtype.val) volume := by
  refine ⟨measurable_subtype_coe, ?_⟩
  rw [(MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E3)).compl).map_comap,
    Subtype.range_coe]
  exact MeasureTheory.restrict_compl_singleton (μ := (volume : Measure E3)) (0 : E3)

/-- The instantiated polar decomposition, with the radial power `finrank - 1 = 2`. -/
theorem sphere_prod_measurePreserving :
    MeasurePreserving (homeomorphUnitSphereProd E3)
      ((volume : Measure E3).comap Subtype.val)
      ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
  simpa using (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd

/-- **A.2 — the polar map is measure preserving onto the physical carrier.** -/
theorem polar_measurePreserving :
    MeasurePreserving polar
      ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2))
      (volume : Measure SpatialPoint) := by
  have hsym : MeasurePreserving (homeomorphUnitSphereProd E3).symm
      ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2))
      ((volume : Measure E3).comap Subtype.val) := by
    have he : MeasurePreserving (homeomorphUnitSphereProd E3).toMeasurableEquiv
        ((volume : Measure E3).comap Subtype.val)
        ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) :=
      sphere_prod_measurePreserving
    simpa using he.symm
  have h := (coords_measurePreserving.comp val_measurePreserving).comp hsym
  simpa [polar, Function.comp_def] using h

theorem polar_measurable : Measurable polar := polar_measurePreserving.measurable

/-! ## A.3 — the nonnegative formula on the physical half-space -/

/-- **A.3 (lintegral form).**  The exact polar formula for the existing
`spatialMeasure`, with no substituted definition of physical energy and no
normalisation constant. -/
theorem lintegral_spatialMeasure (g : SpatialPoint → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂spatialMeasure
      = ∫⁻ r : Ioi (0:ℝ), ∫⁻ ω in Splus, g (polar (ω, r))
          ∂(volume : Measure E3).toSphere ∂Measure.volumeIoiPow 2 := by
  have hind : Measurable (spatialH.indicator g) := by
    refine hg.indicator ?_
    have : Continuous fun z : SpatialPoint => z 2 := continuous_apply 2
    simpa [spatialH] using measurableSet_lt measurable_const this.measurable
  have h1 : ∫⁻ z, g z ∂spatialMeasure = ∫⁻ z, spatialH.indicator g z ∂(volume : Measure SpatialPoint) := by
    rw [spatialMeasure, lintegral_indicator]
    have : Continuous fun z : SpatialPoint => z 2 := continuous_apply 2
    simpa [spatialH] using measurableSet_lt measurable_const this.measurable
  rw [h1, ← polar_measurePreserving.lintegral_comp hind]
  have hpt : ∀ p : sphere (0:E3) 1 × Ioi (0:ℝ),
      spatialH.indicator g (polar p) = (Splus ×ˢ (univ : Set (Ioi (0:ℝ)))).indicator (fun q => g (polar q)) p := by
    intro p
    by_cases hp : p.1 ∈ Splus
    · rw [Set.indicator_of_mem ((polar_mem_spatialH_iff p).2 hp),
        Set.indicator_of_mem (by exact ⟨hp, mem_univ _⟩)]
    · rw [Set.indicator_of_not_mem (fun hh => hp ((polar_mem_spatialH_iff p).1 hh)),
        Set.indicator_of_not_mem (fun hh => hp hh.1)]
  rw [lintegral_congr hpt]
  have hAE : AEMeasurable
      (fun p : sphere (0:E3) 1 × Ioi (0:ℝ) =>
        (Splus ×ˢ (univ : Set (Ioi (0:ℝ)))).indicator (fun q => g (polar q)) p)
      ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) :=
    ((hg.comp polar_measurable).indicator
      (measurableSet_Splus.prod MeasurableSet.univ)).aemeasurable
  rw [lintegral_prod_symm _ hAE]
  refine lintegral_congr (fun r => ?_)
  rw [← lintegral_indicator measurableSet_Splus]
  refine lintegral_congr (fun ω => ?_)
  by_cases hω : ω ∈ Splus
  · rw [Set.indicator_of_mem (show (ω, r) ∈ Splus ×ˢ (univ : Set (Ioi (0:ℝ))) from ⟨hω, mem_univ _⟩),
      Set.indicator_of_mem hω]
  · rw [Set.indicator_of_not_mem (fun hh => hω hh.1), Set.indicator_of_not_mem hω]

/-! ## A.3 (b) — reconciling the subtype radial measure with literal `Ioi 0` integrals

`Measure.volumeIoiPow 2` lives on the subtype `Ioi (0:ℝ)`.  007's estimates are
stated as literal set integrals over `Ioi 0` in `ℝ`.  The bridge is exact: the
subtype measure is Lebesgue with density `r ^ 2`, and no other factor. -/

/-- The polar map with a plain real radius. -/
def polarR (r : ℝ) (ω : sphere (0 : E3) 1) : SpatialPoint := coords (r • (ω : E3))

@[simp] theorem polarR_coe (ω : sphere (0 : E3) 1) (r : Ioi (0:ℝ)) :
    polarR (r : ℝ) ω = polar (ω, r) := rfl

/-- **A.3 (b).**  The radial subtype measure is `r ^ 2 dr` on `Ioi 0`. -/
theorem lintegral_volumeIoiPow (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ r : Ioi (0:ℝ), F (r : ℝ) ∂Measure.volumeIoiPow 2
      = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ 2) * F r := by
  have hd : Measurable fun r : Ioi (0:ℝ) => ENNReal.ofReal ((r : ℝ) ^ 2) :=
    (measurable_subtype_coe.pow_const 2).ennreal_ofReal
  have hg : Measurable fun r : Ioi (0:ℝ) => F (r : ℝ) := hF.comp measurable_subtype_coe
  calc ∫⁻ r : Ioi (0:ℝ), F (r : ℝ) ∂Measure.volumeIoiPow 2
      = ∫⁻ r : Ioi (0:ℝ), ENNReal.ofReal ((r : ℝ) ^ 2) * F (r : ℝ)
          ∂(Measure.comap Subtype.val volume) := by
        rw [Measure.volumeIoiPow]
        simpa [Pi.mul_apply] using
          lintegral_withDensity_eq_lintegral_mul
            (Measure.comap (Subtype.val : Ioi (0:ℝ) → ℝ) volume) hd hg
    _ = _ := lintegral_subtype_comap measurableSet_Ioi
              (fun r => ENNReal.ofReal (r ^ 2) * F r)

/-- **A.3 — the fully unfolded physical polar formula.**

    ∫_{spatialH} g  =  ∫_{r>0} r² ∫_{Splus} g(coords(r·ω)) dσ(ω) dr

with `σ = volume.toSphere`, the actual Haar angular measure. No `4π`, no
probability normalisation, and the total sphere mass is never used. -/
theorem lintegral_spatialMeasure_polar (g : SpatialPoint → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂spatialMeasure
      = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ 2) *
          ∫⁻ ω in Splus, g (polarR r ω) ∂(volume : Measure E3).toSphere := by
  rw [lintegral_spatialMeasure g hg]
  refine lintegral_volumeIoiPow (fun r => ∫⁻ ω in Splus, g (polarR r ω)
      ∂(volume : Measure E3).toSphere) ?_
  have hmeas : Measurable fun q : ℝ × sphere (0 : E3) 1 => g (polarR q.1 q.2) := by
    refine hg.comp ?_
    refine measurable_pi_lambda _ (fun i => ?_)
    have hcomp : Measurable fun q : ℝ × sphere (0 : E3) 1 => ((q.2 : E3) i) :=
      (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd)
    simpa [polarR, coords_smul] using measurable_fst.mul hcomp
  exact hmeas.lintegral_prod_right'

/-! ## A.4 — a reusable nonnegative squared-output formula

This is the shape every later transported quantity takes: a finite sum of squares
of real-valued functions on the physical carrier.  Nothing about an operator is
proved by changing its integration variable; this only moves the variable. -/

/-- **A.4.**  Polar formula for a finite sum of squares on the physical carrier. -/
theorem lintegral_sum_sq_polar {ι : Type*} [Fintype ι] (f : ι → SpatialPoint → ℝ)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ z, ENNReal.ofReal (∑ i, (f i z) ^ 2) ∂spatialMeasure
      = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ 2) *
          ∫⁻ ω in Splus, ENNReal.ofReal (∑ i, (f i (polarR r ω)) ^ 2)
            ∂(volume : Measure E3).toSphere := by
  refine lintegral_spatialMeasure_polar _ ?_
  exact (Finset.univ.measurable_sum fun i _ => ((hf i).pow_const 2)).ennreal_ofReal

end KWPhysPolar

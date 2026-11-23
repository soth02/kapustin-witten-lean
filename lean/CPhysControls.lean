import CPhysConeEnergy

/-! # Controls

Each control rejects a specific wrong statement on a mathematical goal, against the
unmutated Gate A/B/C dependencies.
-/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWPhysControls

open MeasureTheory Measure Set Metric Finset
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWPhysPolar KWPhysDeriv KWPhysConeEnergy KWCSliceJets
open scoped ContDiff ENNReal

/-! ## Control 1 — the supremum norm is not the Euclidean radius -/

/-- In the physical carrier `Fin 3 → ℝ` the coordinate vector `(1,1,0)` has norm
one, but it is **not** on the Euclidean unit sphere: its Euclidean norm is `√2`.
Identifying the two would misnormalise every radial statement. -/
theorem sup_norm_ne_euclidean_radius :
    ‖(![1,1,0] : SpatialPoint)‖ = 1
      ∧ ‖((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1,1,0] : E3)‖ ≠ 1 := by
  constructor
  · refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 ?_) ?_
    · intro i; fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![1,1,0] : SpatialPoint) 0
  · rw [EuclideanSpace.norm_eq]
    have h : ∑ i : Fin 3, ‖((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1,1,0] : E3) i‖ ^ 2 = 2 := by
      simp [Fin.sum_univ_three]
      norm_num
    rw [h]
    intro hc
    have h2 : Real.sqrt 2 ^ 2 = (1:ℝ) ^ 2 := by rw [hc]
    rw [Real.sq_sqrt (by norm_num)] at h2
    norm_num at h2

/-! ## Control 2 — the angular Hardy denominator is not `1` -/

/-- An explicit unit direction with height `1/2`. -/
def uHalf : E3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sqrt 3 / 2, 0, 1/2]

theorem uHalf_mem : uHalf ∈ sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  have h : ∑ i : Fin 3, ‖(uHalf : E3) i‖ ^ 2 = 1 := by
    simp [uHalf, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  rw [h, Real.sqrt_one]

@[simp] theorem uHalf_height : (uHalf : E3) 2 = 1/2 := rfl

/-- **Control 2.**  Replacing `ω₂⁻²` by `1` in the height Hardy identity is false:
at the unit direction with `ω₂ = 1/2` and a nonzero value the two differ by a
factor of four.  Dropping the denominator discards the equatorial singularity. -/
theorem hardy_denominator_load_bearing :
    (1:ℝ) ^ 2 * ((fun _ : SpatialPoint => (1:ℝ)) (polarR 1 ⟨uHalf, uHalf_mem⟩)
        / (polarR 1 ⟨uHalf, uHalf_mem⟩) 2) ^ 2 = 4
      ∧ (4:ℝ) ≠ ((fun _ : SpatialPoint => (1:ℝ)) (polarR 1 ⟨uHalf, uHalf_mem⟩)) ^ 2 := by
  constructor
  · rw [hardy_height (fun _ : SpatialPoint => (1:ℝ)) ⟨uHalf, uHalf_mem⟩ one_pos]
    norm_num [uHalf_height]
  · norm_num

/-! ## Control 3 — the tangential term cannot be dropped -/

/-- The first coordinate function: an actual smooth physical coefficient. -/
def coord0 : SpatialPoint → ℝ := fun z => z 0

theorem coord0_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) coord0 := contDiff_apply ℝ ℝ 0

theorem coord0_partial (z : SpatialPoint) (axis : Fin 3) :
    spatialCoordDeriv coord0 z axis = if axis = 0 then 1 else 0 := by
  unfold spatialCoordDeriv coord0
  by_cases h : axis = 0
  · subst h
    simp
  · have : (fun s : ℝ => Function.update z axis s 0) = fun _ : ℝ => z 0 := by
      funext s; rw [Function.update_of_ne (Ne.symm h)]
    rw [this, if_neg h, deriv_const]

/-- The height direction `e₂`, a unit vector in `Splus`. -/
def uUp : E3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0,0,1]

theorem uUp_mem : uUp ∈ sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  have h : ∑ i : Fin 3, ‖(uUp : E3) i‖ ^ 2 = 1 := by
    simp [uUp, Fin.sum_univ_three]
  rw [h, Real.sqrt_one]

/-- **Control 3.**  A gradient decomposition that keeps only the radial term is
false for an actual smooth coefficient with a nonzero tangential derivative:
along `e₂` the coordinate `z₀` has vanishing radial derivative but unit gradient. -/
theorem tangential_term_load_bearing :
    (1:ℝ) ^ 2 * ∑ j : Fin 3, (spatialCoordDeriv coord0 (polarR 1 ⟨uUp, uUp_mem⟩) j) ^ 2 = 1
      ∧ (1:ℝ) ^ 2 * (radialDeriv coord0 ⟨uUp, uUp_mem⟩ 1) ^ 2 = 0
      ∧ ((1:ℝ) ^ 2 * ∑ j : Fin 3, (spatialCoordDeriv coord0 (polarR 1 ⟨uUp, uUp_mem⟩) j) ^ 2)
          ≠ (1:ℝ) ^ 2 * (radialDeriv coord0 ⟨uUp, uUp_mem⟩ 1) ^ 2 := by
  have hgrad : ∑ j : Fin 3, (spatialCoordDeriv coord0 (polarR 1 ⟨uUp, uUp_mem⟩) j) ^ 2 = 1 := by
    simp [coord0_partial, Fin.sum_univ_three]
  have hrad : radialDeriv coord0 ⟨uUp, uUp_mem⟩ 1 = 0 := by
    rw [radialDeriv_eq coord0_smooth]
    simp [coord0_partial, Fin.sum_univ_three, uUp]
  refine ⟨by rw [hgrad]; norm_num, by rw [hrad]; norm_num, ?_⟩
  rw [hgrad, hrad]
  norm_num

/-! ## Control 4 — the `r²` radial weight cannot be dropped

The guard is an actual shell of positive finite measure.  The angular mass
`σ(Splus)` is never evaluated; it is only shown positive and finite, which is
exactly what makes the two radial weights distinguishable.  Positivity is derived
from Gate A applied to the shell, so no separate sphere-area computation is used. -/

/-- A physical spherical shell of positive height, written without a square root:
`1 < |z|² < 4`. -/
def physShell : Set SpatialPoint :=
  {z | 0 < z 2 ∧ 1 < ∑ i : Fin 3, (z i) ^ 2 ∧ ∑ i : Fin 3, (z i) ^ 2 < 4}

theorem physShell_open : IsOpen physShell := by
  have hc : Continuous fun z : SpatialPoint => ∑ i : Fin 3, (z i) ^ 2 :=
    continuous_finset_sum _ (fun i _ => ((continuous_apply i).pow 2))
  have h2 : Continuous fun z : SpatialPoint => z 2 := continuous_apply 2
  exact (isOpen_lt continuous_const h2).inter
    ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const))

theorem physShell_measurable : MeasurableSet physShell := physShell_open.measurableSet

/-- On the shell the radius is pinned to `(1,2)` and the direction to `Splus`. -/
theorem polarR_mem_physShell (r : ℝ) (hr : 0 < r) (u : sphere (0 : E3) 1) :
    polarR r u ∈ physShell ↔ (u ∈ Splus ∧ 1 < r ^ 2 ∧ r ^ 2 < 4) := by
  have hsum : ∑ i : Fin 3, (polarR r u i) ^ 2 = r ^ 2 := by
    have hh : ∀ i : Fin 3, (polarR r u i) ^ 2 = r ^ 2 * ((u : E3) i) ^ 2 := by
      intro i; rw [polarR_smul_apply]; ring
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hh i), ← Finset.mul_sum,
      sphere_sq_sum, mul_one]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, by rwa [hsum] at h2, by rwa [hsum] at h3⟩
    show 0 < (u : E3) 2
    have hp : 0 < r * (u : E3) 2 := h1
    nlinarith [hp, hr]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨mul_pos hr h1, by rwa [hsum], by rwa [hsum]⟩

theorem physShell_pos : 0 < volume physShell := by
  have hs : ∑ i : Fin 3, ((![0,0,(3:ℝ)/2] : SpatialPoint) i) ^ 2 = 9/4 := by
    rw [Fin.sum_univ_three]
    show ((0:ℝ))^2 + (0:ℝ)^2 + ((3:ℝ)/2)^2 = 9/4
    norm_num
  have hne : (![0,0,(3:ℝ)/2] : SpatialPoint) ∈ physShell := by
    refine ⟨?_, ?_, ?_⟩
    · show (0:ℝ) < 3/2; norm_num
    · rw [hs]; norm_num
    · rw [hs]; norm_num
  exact physShell_open.measure_pos volume ⟨_, hne⟩

/-- Gate A, applied to the shell indicator: the shell volume is the radial integral
of `r²` against a constant angular mass. -/
theorem shell_volume_formula :
    volume physShell
      = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ 2) *
          ((if 1 < r ^ 2 ∧ r ^ 2 < 4 then (1:ℝ≥0∞) else 0)
            * (volume : Measure E3).toSphere Splus) := by
  have hsub : physShell ⊆ spatialH := fun z hz => hz.1
  have hmeas : Measurable (physShell.indicator (fun _ => (1:ℝ≥0∞))) :=
    measurable_const.indicator physShell_measurable
  have hvol : volume physShell
      = ∫⁻ z, physShell.indicator (fun _ => (1:ℝ≥0∞)) z ∂spatialMeasure := by
    rw [spatialMeasure, lintegral_indicator physShell_measurable,
      Measure.restrict_restrict physShell_measurable,
      Set.inter_eq_self_of_subset_left hsub]
    simp
  rw [hvol, lintegral_spatialMeasure_polar _ hmeas]
  refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (Filter.Eventually.of_forall (fun r hr => ?_)))
  have hr0 : (0:ℝ) < r := hr
  show ENNReal.ofReal (r ^ 2) *
      (∫⁻ u in Splus, physShell.indicator (fun _ => (1:ℝ≥0∞)) (polarR r u)
        ∂(volume : Measure E3).toSphere) = _
  congr 1
  by_cases hc : 1 < r ^ 2 ∧ r ^ 2 < 4
  · rw [if_pos hc, ← setLIntegral_const Splus]
    refine setLIntegral_congr_fun measurableSet_Splus
      (Filter.Eventually.of_forall (fun u hu => ?_))
    rw [Set.indicator_of_mem ((polarR_mem_physShell r hr0 u).2 ⟨hu, hc.1, hc.2⟩)]
  · rw [if_neg hc, zero_mul]
    have hz : ∀ᵐ u ∂(volume : Measure E3).toSphere, u ∈ Splus →
        physShell.indicator (fun _ => (1:ℝ≥0∞)) (polarR r u) = (fun _ => (0:ℝ≥0∞)) u :=
      Filter.Eventually.of_forall (fun u _ => Set.indicator_of_not_mem
        (fun hh => hc (let h := (polarR_mem_physShell r hr0 u).1 hh; ⟨h.2.1, h.2.2⟩)) _)
    rw [setLIntegral_congr_fun measurableSet_Splus hz]
    simp

/-- **Control 4.**  The angular mass is positive and finite, and the `r²` weight is
therefore not interchangeable with `1`: at radius `2` the two differ. -/
theorem radial_weight_load_bearing :
    0 < (volume : Measure E3).toSphere Splus
      ∧ (volume : Measure E3).toSphere Splus ≠ ⊤
      ∧ ENNReal.ofReal ((2:ℝ) ^ 2) * (volume : Measure E3).toSphere Splus
          ≠ (1:ℝ≥0∞) * (volume : Measure E3).toSphere Splus := by
  have hfin : (volume : Measure E3).toSphere Splus ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ _))
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne
  have hpos : 0 < (volume : Measure E3).toSphere Splus := by
    rcases eq_or_lt_of_le (zero_le ((volume : Measure E3).toSphere Splus)) with h0 | h0
    · exfalso
      have := physShell_pos
      rw [shell_volume_formula, ← h0] at this
      simp at this
    · exact h0
  refine ⟨hpos, hfin, ?_⟩
  intro hc
  have h4 : ENNReal.ofReal ((2:ℝ) ^ 2) = 4 := by
    rw [show ((2:ℝ)^2) = (4:ℝ) by norm_num]
    simp
  rw [h4] at hc
  have hcancel := (ENNReal.mul_left_inj hpos.ne' hfin).mp hc
  norm_num at hcancel

end KWPhysControls
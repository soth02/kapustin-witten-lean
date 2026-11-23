import CPhysWitness

/-! # Completion item 2 (+ item 5) — support separation and the restricted inverse

For **every** `SliceCore v`, compact topological support inside positive height
gives a fixed positive finite Euclidean radial interval and a compact angular
region bounded away from the equator.  The zero field is handled.  The restricted
upper-half-space inverse of the polar map is packaged here with its two inverse
laws and measurability, rather than left implicit in `polar_mem_spatialH_iff`.
-/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWCorePolarSupport

open MeasureTheory Measure Set Metric Finset Filter
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWPhysPolar KWPhysDeriv KWPhysConeEnergy KWCSliceJets KWRegularityImports
open scoped ContDiff Topology

/-! ## The Euclidean radius on the physical carrier -/

/-- The physical carrier point, read in the Euclidean model. -/
def toE (z : SpatialPoint) : E3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm z

@[simp] theorem toE_apply (z : SpatialPoint) (i : Fin 3) : toE z i = z i := rfl
@[simp] theorem coords_toE (z : SpatialPoint) : coords (toE z) = z := rfl

/-- The **Euclidean** radius, not the supremum norm of the carrier. -/
def rad (z : SpatialPoint) : ℝ := Real.sqrt (∑ i : Fin 3, (z i) ^ 2)

theorem rad_eq_norm (z : SpatialPoint) : rad z = ‖toE z‖ := by
  rw [rad, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem rad_nonneg (z : SpatialPoint) : 0 ≤ rad z := Real.sqrt_nonneg _

theorem rad_continuous : Continuous rad :=
  Real.continuous_sqrt.comp (continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2))

/-- Each coordinate is dominated by the Euclidean radius; in particular the height
ratio never exceeds one. -/
theorem abs_le_rad (z : SpatialPoint) (i : Fin 3) : |z i| ≤ rad z := by
  rw [rad, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  exact Finset.single_le_sum (f := fun k => (z k) ^ 2) (fun k _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem rad_pos_of_height {z : SpatialPoint} (hz : 0 < z 2) : 0 < rad z :=
  lt_of_lt_of_le (abs_pos.mpr (ne_of_gt hz)) (abs_le_rad z 2)

@[simp] theorem rad_polarR {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    rad (polarR r u) = r := by
  have hsum : ∑ i : Fin 3, (polarR r u i) ^ 2 = r ^ 2 := by
    have hh : ∀ i : Fin 3, (polarR r u i) ^ 2 = r ^ 2 * ((u : E3) i) ^ 2 := by
      intro i; rw [polarR_smul_apply]; ring
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hh i), ← Finset.mul_sum,
      sphere_sq_sum, mul_one]
  rw [rad, hsum, Real.sqrt_sq hr.le]

/-! ## Item 5 — the restricted inverse on the upper half-space -/

/-- The direction of a point of positive height. -/
def dirOf (z : SpatialPoint) (hz : 0 < z 2) : sphere (0 : E3) 1 :=
  ⟨(rad z)⁻¹ • toE z, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (rad_nonneg z), ← rad_eq_norm]
    exact inv_mul_cancel₀ (ne_of_gt (rad_pos_of_height hz))⟩

/-- The radius of a point of positive height. -/
def radOf (z : SpatialPoint) (hz : 0 < z 2) : Ioi (0 : ℝ) := ⟨rad z, rad_pos_of_height hz⟩

/-- **Inverse law 1.**  Polar coordinates reconstruct the point. -/
theorem polar_dirOf_radOf (z : SpatialPoint) (hz : 0 < z 2) :
    polar (dirOf z hz, radOf z hz) = z := by
  show coords ((rad z) • ((rad z)⁻¹ • toE z)) = z
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (rad_pos_of_height hz)), one_smul, coords_toE]

/-- **Inverse law 2.**  The polar map is inverted on the sphere/radius side. -/
theorem radOf_polar {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1)
    (hz : 0 < polarR r u 2) : (radOf (polarR r u) hz : ℝ) = r := rad_polarR hr u

theorem dirOf_polar {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1)
    (hz : 0 < polarR r u 2) : dirOf (polarR r u) hz = u := by
  apply Subtype.ext
  show (rad (polarR r u))⁻¹ • toE (polarR r u) = (u : E3)
  rw [rad_polarR hr u, show toE (polarR r u) = r • (u : E3) from rfl, smul_smul,
    inv_mul_cancel₀ (ne_of_gt hr), one_smul]

theorem rad_measurable : Measurable rad := rad_continuous.measurable

/-! ## Item 2 — support separation for every core -/

/-- Partial derivatives do not enlarge the topological support. -/
theorem tsupport_spatialCoordDeriv_subset (f : SpatialPoint → ℝ) (axis : Fin 3) :
    tsupport (fun z => spatialCoordDeriv f z axis) ⊆ tsupport f := by
  refine closure_minimal (fun z hz => ?_) isClosed_closure
  by_contra hns
  refine hz ?_
  rw [not_mem_tsupport_iff_eventuallyEq] at hns
  have hcont : Continuous fun s : ℝ => Function.update z axis s :=
    continuous_pi (fun j => by
      by_cases hj : j = axis
      · subst hj; simpa [Function.update_self] using continuous_id
      · simpa [Function.update_of_ne hj] using continuous_const)
  have htend : Filter.Tendsto (fun s : ℝ => Function.update z axis s)
      (nhds (z axis)) (nhds z) := by
    have := hcont.tendsto (z axis)
    rwa [Function.update_eq_self] at this
  have hline : (fun s : ℝ => f (Function.update z axis s))
      =ᶠ[nhds (z axis)] fun _ : ℝ => (0 : ℝ) := htend.eventually hns
  show spatialCoordDeriv f z axis = 0
  rw [spatialCoordDeriv, hline.deriv_eq]
  simp

/-- **Item 2.**  Every core has a fixed positive finite Euclidean radial interval
and a uniform positive lower bound on the height ratio, so its support is a compact
angular region away from the equator.  The zero field is included: the two positive
lower bounds are produced by a lemma that handles the empty support. -/
theorem core_support_separation (v : SliceCorrection) (hv : SliceCore v) :
    ∃ c d δ : ℝ, 0 < c ∧ c < d ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ z ∈ tsupport (sliceValue v), c ≤ rad z ∧ rad z ≤ d ∧ δ * rad z ≤ z 2 := by
  set K := tsupport (sliceValue v) with hKdef
  have hcomp : IsCompact K := hv.2.1
  have hpos : ∀ z ∈ K, 0 < z 2 := fun z hz => hv.2.2 hz
  have hradpos : ∀ z ∈ K, 0 < rad z := fun z hz => rad_pos_of_height (hpos z hz)
  obtain ⟨c, hc0, hc⟩ := hcomp.exists_forall_le' rad_continuous.continuousOn hradpos
  have hratio_cont : ContinuousOn (fun z : SpatialPoint => z 2 / rad z) K :=
    ContinuousOn.div (Continuous.continuousOn (continuous_apply 2))
      rad_continuous.continuousOn (fun z hz => ne_of_gt (hradpos z hz))
  have hratio_pos : ∀ z ∈ K, 0 < z 2 / rad z :=
    fun z hz => div_pos (hpos z hz) (hradpos z hz)
  obtain ⟨δ0, hδ0, hδ⟩ := hcomp.exists_forall_le' hratio_cont hratio_pos
  rcases K.eq_empty_or_nonempty with hE | hNE
  · refine ⟨c, c + 1, min δ0 1, hc0, by linarith, lt_min hδ0 one_pos,
      min_le_right _ _, fun z hz => ?_⟩
    rw [hE] at hz
    exact absurd hz (Set.not_mem_empty z)
  · obtain ⟨b, hbK, hbmax⟩ := hcomp.exists_isMaxOn hNE rad_continuous.continuousOn
    refine ⟨c, rad b + 1, min δ0 1, hc0, by linarith [hc b hbK], lt_min hδ0 one_pos,
      min_le_right _ _, fun z hz => ?_⟩
    refine ⟨hc z hz, by linarith [isMaxOn_iff.mp hbmax z hz], ?_⟩
    have hr := hradpos z hz
    have hd : min δ0 1 ≤ z 2 / rad z := le_trans (min_le_left _ _) (hδ z hz)
    rw [le_div_iff₀ hr] at hd
    linarith [hd]

/-- The transported form: on the support the Euclidean radius sits in `[c,d]` and
the direction's height ratio is at least `δ`, i.e. the angular support is a compact
region away from the equator. -/
theorem polar_support_bounds (v : SliceCorrection)
    {c d δ : ℝ}
    (hb : ∀ z ∈ tsupport (sliceValue v), c ≤ rad z ∧ rad z ≤ d ∧ δ * rad z ≤ z 2)
    {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1)
    (hmem : polarR r u ∈ tsupport (sliceValue v)) :
    c ≤ r ∧ r ≤ d ∧ δ ≤ (u : E3) 2 := by
  obtain ⟨h1, h2, h3⟩ := hb _ hmem
  rw [rad_polarR hr u] at h1 h2 h3
  refine ⟨h1, h2, ?_⟩
  have hh : polarR r u 2 = r * (u : E3) 2 := rfl
  rw [hh] at h3
  by_contra hcon
  push_neg at hcon
  nlinarith [h3, hr, hcon]

end KWCorePolarSupport
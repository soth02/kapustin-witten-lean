import KerRealRadialSolve1027
import KerRealRadialLaplacian1025
set_option autoImplicit false
noncomputable section
namespace KerRealRadialSpatialSupport1054
open KWA3StaticSlices KerRealRadialSolve1027 KerRealRadialLaplacian1025
open MeasureTheory Set
open scoped ContDiff

/-- Right-tail vanishing of the named primitive `radialP H R` on `[R, ∞)`, derived directly
from `radialA_eq_zero` and interval-integral congruence under the D3 guards. -/
theorem radialP_eq_zero_of_ge (H : ℝ → ℝ)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) (R : ℝ) (hR : 0 < R)
    (hsupp : ∀ t : ℝ, R ≤ t → H t = 0)
    (hmass : (∫ t in (0 : ℝ)..R, Real.sqrt t * H t) = 0)
    (s : ℝ) (hs : R ≤ s) :
    radialP H R s = 0 := by
  rw [radialP, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  · intro x hx
    rw [Set.uIcc_of_le hs] at hx
    exact radialA_eq_zero H hH.continuous R hR hsupp hmass x hx.1

/-- Continuity of the Euclidean squared radius `radialQ z = ∑ j : Fin 3, z j ^ 2`. -/
theorem continuous_radialQ : Continuous radialQ := by
  unfold radialQ
  exact continuous_finset_sum Finset.univ fun j _ => (continuous_apply j).pow 2

/-- The `radialQ` sublevel `{z : SpatialPoint | radialQ z ≤ R}` is closed. -/
theorem isClosed_sublevel_radialQ (R : ℝ) :
    IsClosed {z : SpatialPoint | radialQ z ≤ R} :=
  isClosed_le continuous_radialQ continuous_const

/-- Each coordinate square is bounded by `radialQ z`. -/
theorem coord_sq_le_radialQ (z : SpatialPoint) (j : Fin 3) :
    z j ^ 2 ≤ radialQ z :=
  Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ j)

/-- On `{z | radialQ z ≤ R}` with `0 ≤ R`, each coordinate lies in `[-√R, √R]`. -/
theorem coord_mem_Icc_of_radialQ_le {R : ℝ} (hR : 0 ≤ R) {z : SpatialPoint}
    (hz : radialQ z ≤ R) (j : Fin 3) :
    z j ∈ Set.Icc (-Real.sqrt R) (Real.sqrt R) := by
  have hsq : z j ^ 2 ≤ R := (coord_sq_le_radialQ z j).trans hz
  have hsqrt_sq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR
  have hsqrt_nonneg : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
  refine Set.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩

/-- The closed `radialQ` sublevel lies in the closed Pi cube of radius `√R`. -/
theorem sublevel_radialQ_subset_pi_cube {R : ℝ} (hR : 0 ≤ R) :
    {z : SpatialPoint | radialQ z ≤ R} ⊆
      Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-Real.sqrt R) (Real.sqrt R)) := by
  intro z hz j _
  exact coord_mem_Icc_of_radialQ_le hR hz j

/-- The closed Pi cube of radius `√R` is compact. -/
theorem isCompact_pi_cube (R : ℝ) :
    IsCompact (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-Real.sqrt R) (Real.sqrt R))) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- The closed Pi cube of radius `√R` lies in the Pi metric `closedBall 0 (√R)`. -/
theorem pi_cube_subset_closedBall (R : ℝ) :
    Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-Real.sqrt R) (Real.sqrt R)) ⊆
      Metric.closedBall (0 : SpatialPoint) (Real.sqrt R) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_pi_le_iff (Real.sqrt_nonneg R)]
  intro j
  rw [Pi.zero_apply, Real.dist_eq, sub_zero]
  exact abs_le.mpr (hz j (Set.mem_univ j))

/-- The closed `radialQ` sublevel `{z : SpatialPoint | radialQ z ≤ R}` is compact for `0 ≤ R`. -/
theorem isCompact_sublevel_radialQ {R : ℝ} (hR : 0 ≤ R) :
    IsCompact {z : SpatialPoint | radialQ z ≤ R} :=
  (ProperSpace.isCompact_closedBall (0 : SpatialPoint) (Real.sqrt R)).of_isClosed_subset
    (isClosed_sublevel_radialQ R)
    ((sublevel_radialQ_subset_pi_cube hR).trans (pi_cube_subset_closedBall R))

/-- Topological support of the spatial composition `z ↦ radialP H R (radialQ z)` lies in
`{z : SpatialPoint | radialQ z ≤ R}`. -/
theorem tsupport_radialP_radialQ_subset (H : ℝ → ℝ)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) (R : ℝ) (hR : 0 < R)
    (hsupp : ∀ t : ℝ, R ≤ t → H t = 0)
    (hmass : (∫ t in (0 : ℝ)..R, Real.sqrt t * H t) = 0) :
    tsupport (fun z : SpatialPoint => radialP H R (radialQ z)) ⊆
      {z : SpatialPoint | radialQ z ≤ R} := by
  refine closure_minimal ?_ (isClosed_sublevel_radialQ R)
  intro z hz
  rw [Function.mem_support] at hz
  change radialQ z ≤ R
  by_contra hlt
  push_neg at hlt
  exact hz (radialP_eq_zero_of_ge H hH R hR hsupp hmass (radialQ z) hlt.le)

theorem radialP_spatial_compact_support (H : ℝ → ℝ)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) (R : ℝ) (hR : 0 < R)
    (hsupp : ∀ t : ℝ, R ≤ t → H t = 0)
    (hmass : (∫ t in (0 : ℝ)..R, Real.sqrt t * H t) = 0) :
    tsupport (fun z : SpatialPoint => radialP H R (radialQ z)) ⊆
        {z : SpatialPoint | radialQ z ≤ R} ∧
      HasCompactSupport (fun z : SpatialPoint => radialP H R (radialQ z)) := by
  have hsub : tsupport (fun z : SpatialPoint => radialP H R (radialQ z)) ⊆
      {z : SpatialPoint | radialQ z ≤ R} :=
    tsupport_radialP_radialQ_subset H hH R hR hsupp hmass
  exact ⟨hsub, (isCompact_sublevel_radialQ hR.le).of_isClosed_subset (isClosed_tsupport _) hsub⟩

end KerRealRadialSpatialSupport1054

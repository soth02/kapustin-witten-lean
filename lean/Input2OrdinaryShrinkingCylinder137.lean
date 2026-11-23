import BGBGradBound256
set_option autoImplicit false
open Filter Set
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget KWHGradGT313
open scoped Topology
namespace Input2OrdinaryShrinkingCylinder137

/-! Moving radius-`y/2` spatial cylinders over a compact root-free set `K`.
The footprint of `r` over the centre `q` keeps the centre time `q 0` and the
planar coordinates `r 1, r 2`; `sdist2` ignores time, and `U d` and
`boundaryModulus d` do not read it either (staticity, `liftSpatial`). -/

/-- The two-root polynomial is continuous in the point (it reads only axes 1, 2). -/
theorem polynomial_continuous (d : KWTargetApproximation.Data) :
    Continuous (fun p : KWTargetPerturbation.Point =>
      KWComplexRootPotential.polynomial (roots d) (p 1) (p 2)) := by
  simp only [roots, KWComplexRootPotential.polynomial, KWComplexRootPotential.factor,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  fun_prop

theorem extendPoint_zero_continuous :
    Continuous (fun q : BoundaryPoint => extendPoint q 0) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [extendPoint] <;> fun_prop

/-- `B = |P|` on the boundary is continuous, so `ordinaryBoundary d = {B > 0}` is open. -/
theorem boundaryModulus_continuous (d : KWTargetApproximation.Data) :
    Continuous (boundaryModulus d) := by
  have hRe : Continuous (fun q : BoundaryPoint => Pr d (extendPoint q 0)) :=
    (Complex.continuous_re.comp (polynomial_continuous d)).comp extendPoint_zero_continuous
  have hIm : Continuous (fun q : BoundaryPoint => KWTargetApproximation.Pi d (extendPoint q 0)) :=
    (Complex.continuous_im.comp (polynomial_continuous d)).comp extendPoint_zero_continuous
  exact ((hRe.pow 2).add (hIm.pow 2)).sqrt

theorem ordinaryBoundary_isOpen (d : KWTargetApproximation.Data) :
    IsOpen (ordinaryBoundary d) :=
  isOpen_lt continuous_const (boundaryModulus_continuous d)

/-- The spatial cylinder inequality, read in coordinates. -/
theorem sdist2_extendPoint (q : BoundaryPoint) (y : ℝ) (r : KWTargetPerturbation.Point) :
    sdist2 (extendPoint q y) r = (r 1 - q 1) ^ 2 + (r 2 - q 2) ^ 2 + (r 3 - y) ^ 2 := by
  simp [sdist2, extendPoint]

theorem abs_le_half_of_sq {a y : ℝ} (hy : 0 < y) (h : a ^ 2 ≤ (y / 2) ^ 2) : |a| ≤ y / 2 := by
  have := sq_le_sq.mp h
  rwa [abs_of_pos (by positivity : (0 : ℝ) < y / 2)] at this

/-- On the radius-`y/2` cylinder the footprint is within `y/2` of the centre
(sup metric on `Fin 3 → ℝ`; the time coordinate is the centre's). -/
theorem footprint_dist (q : BoundaryPoint) (y : ℝ) (hy : 0 < y)
    (r : KWTargetPerturbation.Point)
    (hr : sdist2 (extendPoint q y) r ≤ (y / 2) ^ 2) :
    dist (fun i : Fin 3 => if i = 0 then q 0 else if i = 1 then r 1 else r 2) q ≤ y / 2 := by
  rw [sdist2_extendPoint] at hr
  have h1 : |r 1 - q 1| ≤ y / 2 :=
    abs_le_half_of_sq hy (by nlinarith [sq_nonneg (r 2 - q 2), sq_nonneg (r 3 - y)])
  have h2 : |r 2 - q 2| ≤ y / 2 :=
    abs_le_half_of_sq hy (by nlinarith [sq_nonneg (r 1 - q 1), sq_nonneg (r 3 - y)])
  rw [dist_pi_le_iff (by positivity)]
  intro i
  fin_cases i
  · simp; positivity
  · simpa [Real.dist_eq] using h1
  · simpa [Real.dist_eq] using h2

/-- On the radius-`y/2` cylinder the height lies in `[y/2, 3y/2]`. -/
theorem height_bounds (q : BoundaryPoint) (y : ℝ) (hy : 0 < y)
    (r : KWTargetPerturbation.Point)
    (hr : sdist2 (extendPoint q y) r ≤ (y / 2) ^ 2) :
    y / 2 ≤ r 3 ∧ r 3 ≤ 3 * y / 2 := by
  rw [sdist2_extendPoint] at hr
  have h3 := abs_le.mp (abs_le_half_of_sq hy
    (by nlinarith [sq_nonneg (r 1 - q 1), sq_nonneg (r 2 - q 2)] : (r 3 - y) ^ 2 ≤ (y / 2) ^ 2))
  constructor <;> linarith [h3.1, h3.2]

/-- Staticity: `U d` reads only the spatial axes, so it agrees with its value over the footprint. -/
theorem U_footprint (d : KWTargetApproximation.Data) (q : BoundaryPoint)
    (r : KWTargetPerturbation.Point) :
    U d r = U d (extendPoint
      (fun i : Fin 3 => if i = 0 then q 0 else if i = 1 then r 1 else r 2) (r 3)) := by
  simp [U, KWScalarCoordinateBridge.liftSpatial, KWScalarCoordinateBridge.spatialPoint,
    extendPoint]

theorem ordinary_footprint_thickening
    (d : KWTargetApproximation.Data)
    (K : Set BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ ordinaryBoundary d) :
    ∃ K' : Set BoundaryPoint, IsCompact K' ∧ K ⊆ K' ∧
      K' ⊆ ordinaryBoundary d ∧
      ∃ eta : ℝ, 0 < eta ∧
        ∀ q : BoundaryPoint, q ∈ K →
        ∀ y : ℝ, 0 < y → y < eta →
        ∀ r : KWTargetPerturbation.Point,
          sdist2 (extendPoint q y) r ≤ (y / 2) ^ 2 →
          (fun i : Fin 3 => if i = 0 then q 0 else
            if i = 1 then r 1 else r 2) ∈ K' := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open (ordinaryBoundary_isOpen d) hOrd
  refine ⟨Metric.cthickening δ K, hK.cthickening, Metric.self_subset_cthickening K, hsub,
    δ, hδ, ?_⟩
  intro q hq y hy hyη r hr
  exact Metric.mem_cthickening_of_dist_le _ q δ K hq
    ((footprint_dist q y hy r hr).trans (by linarith))

/-- The frozen-centre estimate at one footprint point. -/
theorem amplitude_step (d : KWTargetApproximation.Data) (q q' : BoundaryPoint) (h eps : ℝ)
    (hh : 0 < h) (hBq' : 0 < boundaryModulus d q')
    (hA : |U d (extendPoint q' h) - Real.log (h * boundaryModulus d q')| < eps / 2)
    (hB : |Real.log (boundaryModulus d q') - Real.log (boundaryModulus d q)| < eps / 2) :
    |U d (extendPoint q' h) - Real.log h - Real.log (boundaryModulus d q)| ≤ eps := by
  rw [Real.log_mul hh.ne' hBq'.ne'] at hA
  obtain ⟨hA1, hA2⟩ := abs_lt.mp hA
  obtain ⟨hB1, hB2⟩ := abs_lt.mp hB
  rw [abs_le]
  constructor <;> linarith

theorem frozen_log_amplitude
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ ordinaryBoundary d) :
    ∀ eps : ℝ, 0 < eps →
      ∃ eta : ℝ, 0 < eta ∧
        ∀ q : BoundaryPoint, q ∈ K →
        ∀ y : ℝ, 0 < y → y < eta →
        ∀ r : KWTargetPerturbation.Point,
          sdist2 (extendPoint q y) r ≤ (y / 2) ^ 2 →
          |U d r - Real.log (r 3) - Real.log (boundaryModulus d q)| ≤ eps := by
  intro eps heps
  obtain ⟨K', hK', hKK', hK'O, η1, hη1, hfoot⟩ := ordinary_footprint_thickening d K hK hOrd
  -- S3 on the one compact ordinary set `K'` (not on the whole ordinary boundary)
  have hS3 := hs.2.2.2 K' hK' hK'O
  rw [Metric.tendstoUniformlyOn_iff] at hS3
  obtain ⟨u, hu, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hS3 (eps / 2) (by linarith))
  have hu0 : 0 < u := hu
  -- uniform continuity of `log B` on `K'`
  have hcont : ContinuousOn (fun q => Real.log (boundaryModulus d q)) K' :=
    (boundaryModulus_continuous d).continuousOn.log (fun q hq => (hK'O hq).ne')
  obtain ⟨δ2, hδ2, hδ2'⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK'.uniformContinuousOn_of_continuous hcont)
      (eps / 2) (by linarith)
  refine ⟨min η1 (min (2 * u / 3) δ2), lt_min hη1 (lt_min (by positivity) hδ2), ?_⟩
  intro q hq y hy hyη r hr
  have hy1 : y < η1 := lt_of_lt_of_le hyη (min_le_left _ _)
  have hy2 : y < 2 * u / 3 :=
    lt_of_lt_of_le hyη ((min_le_right _ _).trans (min_le_left _ _))
  have hy3 : y < δ2 := lt_of_lt_of_le hyη ((min_le_right _ _).trans (min_le_right _ _))
  have hq'K := hfoot q hq y hy hy1 r hr
  have hdist := footprint_dist q y hy r hr
  obtain ⟨hlo, hhi⟩ := height_bounds q y hy r hr
  have hr3 : r 3 ∈ Ioo (0 : ℝ) u := ⟨by linarith, by linarith⟩
  rw [U_footprint d q r]
  refine amplitude_step d q _ (r 3) eps hr3.1 (hK'O hq'K) ?_ ?_
  · have h' := hIoo hr3 _ hq'K
    rwa [Real.dist_eq, zero_sub, abs_neg] at h'
  · have h' := hδ2' _ hq'K q (hKK' hq) (by linarith)
    rwa [Real.dist_eq] at h'

end Input2OrdinaryShrinkingCylinder137

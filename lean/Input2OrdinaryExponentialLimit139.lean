import Input2OrdinaryShrinkingCylinder137
set_option autoImplicit false
open Filter Set KWTargetApproximation KWTargetBoundary
open scoped Topology
namespace Input2OrdinaryExponentialLimit139

/-- First discriminator (T6): at positive height `0 < y` and ordinary boundary point
`0 < boundaryModulus d q`, exact exponent algebra rewrites the scaled exponential amplitude
`y * B(q) * exp(-U(q, y))` as `exp(-(U(q, y) - log(y * B(q))))`. -/
theorem scaled_exp_eq
    (d : KWTargetApproximation.Data) (q : BoundaryPoint) (y : ℝ)
    (hy : 0 < y) (hB : 0 < boundaryModulus d q) :
    y * boundaryModulus d q * Real.exp (-(U d (extendPoint q y))) =
      Real.exp (-(U d (extendPoint q y) - Real.log (y * boundaryModulus d q))) := by
  have h : -(U d (extendPoint q y) - Real.log (y * boundaryModulus d q)) =
      Real.log (y * boundaryModulus d q) + -(U d (extendPoint q y)) := by ring
  rw [h, Real.exp_add, Real.exp_log (mul_pos hy hB)]

theorem ordinary_scaled_exponential
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ ordinaryBoundary d) :
    TendstoUniformlyOn
      (fun (y : ℝ) (q : BoundaryPoint) =>
        y * boundaryModulus d q * Real.exp (-(U d (extendPoint q y))))
      (fun _ : BoundaryPoint => (1 : ℝ)) (𝓝[>] (0 : ℝ)) K := by
  have hcont : ContinuousAt (fun t : ℝ => Real.exp (-t)) 0 :=
    (Real.continuous_exp.comp continuous_neg).continuousAt
  have hS3 := Metric.tendstoUniformlyOn_iff.mp (hs.2.2.2 K hK hOrd)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), 0 < y := self_mem_nhdsWithin
  filter_upwards [hS3 δ hδ, hpos] with y hyS3 hy q hq
  have hB : 0 < boundaryModulus d q := hOrd hq
  rw [scaled_exp_eq d q y hy hB, dist_comm]
  have hk : dist (U d (extendPoint q y) - Real.log (y * boundaryModulus d q)) 0 < δ := by
    rw [dist_comm]
    exact hyS3 q hq
  simpa using hδ' hk

/-- T6 refutation (under the kept hypotheses): replacing `exp(-U)` with `exp(+U)` is false on `K`
at any point `q ∈ K`, since the product of the two limits at `q` is `(y * B(q))^2 → 0 ≠ 1`. -/
theorem wrong_pos_exp_false
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ ordinaryBoundary d) (q : BoundaryPoint) (hq : q ∈ K) :
    ¬ TendstoUniformlyOn
      (fun (y : ℝ) (q : BoundaryPoint) =>
        y * boundaryModulus d q * Real.exp (U d (extendPoint q y)))
      (fun _ : BoundaryPoint => (1 : ℝ)) (𝓝[>] (0 : ℝ)) K := by
  intro hbad
  have hgood := (ordinary_scaled_exponential d hs K hK hOrd).tendsto_at hq
  have hbadq := hbad.tendsto_at hq
  have hmul := hgood.mul hbadq
  have hprod : (fun y : ℝ =>
      (y * boundaryModulus d q * Real.exp (-(U d (extendPoint q y)))) *
      (y * boundaryModulus d q * Real.exp (U d (extendPoint q y)))) =
      (fun y : ℝ => (y * boundaryModulus d q) ^ 2) := by
    funext y
    have hexp : Real.exp (-(U d (extendPoint q y))) * Real.exp (U d (extendPoint q y)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      (y * boundaryModulus d q * Real.exp (-(U d (extendPoint q y)))) *
          (y * boundaryModulus d q * Real.exp (U d (extendPoint q y)))
        = (y * boundaryModulus d q) ^ 2 *
            (Real.exp (-(U d (extendPoint q y))) * Real.exp (U d (extendPoint q y))) := by ring
      _ = (y * boundaryModulus d q) ^ 2 * 1 := by rw [hexp]
      _ = (y * boundaryModulus d q) ^ 2 := mul_one _
  rw [hprod, mul_one] at hmul
  have hcont : Continuous (fun y : ℝ => (y * boundaryModulus d q) ^ 2) := by fun_prop
  have h0 : Tendsto (fun y : ℝ => (y * boundaryModulus d q) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  exact one_ne_zero (tendsto_nhds_unique hmul h0)

/-- T6 refutation specialized to the planner point `q = ![0, 1, 0]`. -/
theorem wrong_pos_exp_at_planner_q
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ ordinaryBoundary d) (hq : (![0, 1, 0] : BoundaryPoint) ∈ K) :
    ¬ TendstoUniformlyOn
      (fun (y : ℝ) (q : BoundaryPoint) =>
        y * boundaryModulus d q * Real.exp (U d (extendPoint q y)))
      (fun _ : BoundaryPoint => (1 : ℝ)) (𝓝[>] (0 : ℝ)) K :=
  wrong_pos_exp_false d hs K hK hOrd ![0, 1, 0] hq

/-- T6 refutation evaluated directly at the explicit planner datum
`a = 0, U = log(y(x^2+z^2) + 4y^3/3), q = ![0, 1, 0]`. -/
theorem wrong_pos_exp_planner_datum :
    let d : KWTargetApproximation.Data :=
      { a := 0
        profile := fun _ _ => 0
        planarCutoff := fun _ _ => 0
        r1 := 0
        r2 := 0
        Y := 0
        interpolation := fun _ => 0
        heightCutoff := fun _ => 0
        scalar := fun p => Real.log (p.2.2 * (p.1 ^ 2 + p.2.1 ^ 2) + 4 * p.2.2 ^ 3 / 3) }
    let q0 : BoundaryPoint := ![0, 1, 0]
    IsCompact ({q0} : Set BoundaryPoint) ∧
    ({q0} : Set BoundaryPoint) ⊆ ordinaryBoundary d ∧
    ¬ TendstoUniformlyOn
      (fun (y : ℝ) (q : BoundaryPoint) =>
        y * boundaryModulus d q * Real.exp (U d (extendPoint q y)))
      (fun _ : BoundaryPoint => (1 : ℝ)) (𝓝[>] (0 : ℝ)) ({q0} : Set BoundaryPoint) := by
  intro d q0
  have hB : boundaryModulus d q0 = 1 := by
    simp [d, q0, boundaryModulus, Pr, Pi, KWScalarCoordinateBridge.polyRe,
      KWScalarCoordinateBridge.polyIm, KWComplexRootPotential.polynomial,
      KWComplexRootPotential.factor, roots, extendPoint]
  refine ⟨isCompact_singleton, singleton_subset_iff.mpr (by simp [ordinaryBoundary, hB]), ?_⟩
  intro hbad
  rw [Metric.tendstoUniformlyOn_iff] at hbad
  obtain ⟨u, hu, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hbad (1 / 2) (by norm_num))
  have hu0 : 0 < u := hu
  set y := min (u / 2) (1 / 4)
  have hy0 : 0 < y := lt_min (by positivity) (by norm_num)
  have hyu : y < u := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hy4 : y ≤ 1 / 4 := min_le_right _ _
  have hdist := hIoo ⟨hy0, hyu⟩ q0 (mem_singleton q0)
  have hU : U d (extendPoint q0 y) = Real.log (y + 4 * y ^ 3 / 3) := by
    simp [d, q0, U, KWScalarCoordinateBridge.liftSpatial, KWScalarCoordinateBridge.spatialPoint,
      extendPoint]
  have harg : 0 < y + 4 * y ^ 3 / 3 := by positivity
  rw [hB, hU, Real.exp_log harg, mul_one, Real.dist_eq] at hdist
  have h1 := (abs_lt.mp hdist).2
  nlinarith [sq_nonneg y]

end Input2OrdinaryExponentialLimit139

import Input2OrdinaryScaledLaplacian137
import Input2OrdinaryShrinkingCylinder137
import Input2OrdinaryNormalLogCalculus137
import Application531
set_option autoImplicit false
open Filter Set
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget KWHGradGT313
open scoped Topology
namespace Input2OrdinaryScaledGradient137

/-! GT231 (accepted `KWGT231Repair531.gt231`) at radius `y/2` about `extendPoint q y`, applied to
the frozen-log difference `h = U d - log z₃ - log B(q)`. ORD-BALL supplies the footprint set `K'`
and the amplitude `|h| ≤ δ`; ORD-LAPLACE on `K'` bounds `z₃² Δ U + 1`; ORD-LOG-CALCULUS supplies
`C²` and the derivative laws. Result: `|y ∂_j U - δ_{j2}| ≤ 7δ`. -/

/-- `Δ U` does not read time: at positive height it equals its value at the footprint point
(S1 via `lap_U_S1`; `U d` and `spatialPoint` ignore coordinate `0`). -/
theorem lap_U_footprint (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (q : BoundaryPoint) (r : KWTargetPerturbation.Point) (hr : 0 < r 3) :
    KWHGradGT313.lap (U d) r = KWHGradGT313.lap (U d) (extendPoint
      (fun i : Fin 3 => if i = 0 then q 0 else if i = 1 then r 1 else r 2) (r 3)) := by
  have h3 : 0 < extendPoint
      (fun i : Fin 3 => if i = 0 then q 0 else if i = 1 then r 1 else r 2) (r 3) 3 := by
    simpa [extendPoint] using hr
  have hsp : KWScalarCoordinateBridge.spatialPoint r = KWScalarCoordinateBridge.spatialPoint
      (extendPoint (fun i : Fin 3 => if i = 0 then q 0 else if i = 1 then r 1 else r 2)
        (r 3)) := by
    simp [KWScalarCoordinateBridge.spatialPoint, extendPoint]
  rw [KWHGradGIn347.lap_U_S1 d hs r hr, KWHGradGIn347.lap_U_S1 d hs _ h3,
    ← Input2OrdinaryShrinkingCylinder137.U_footprint d q r, hsp]

/-- The `7δ` estimate: every GT231 antecedent discharged at the actual field. -/
theorem seven_delta
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ ordinaryBoundary d) :
    ∀ δ : ℝ, 0 < δ → ∃ eta : ℝ, 0 < eta ∧
      ∀ q : BoundaryPoint, q ∈ K → ∀ y : ℝ, 0 < y → y < eta → ∀ j : Fin 3,
        |y * KWStaticKWReconstruction.gradient (U d) j (extendPoint q y) -
          (if j = 2 then (1 : ℝ) else 0)| ≤ 7 * δ := by
  intro δ hδ
  obtain ⟨K', hK', _hKK', hK'O, η1, hη1, hfoot⟩ :=
    Input2OrdinaryShrinkingCylinder137.ordinary_footprint_thickening d K hK hOrd
  obtain ⟨η2, hη2, hamp⟩ :=
    Input2OrdinaryShrinkingCylinder137.frozen_log_amplitude d hs K hK hOrd δ hδ
  have hL := Input2OrdinaryScaledLaplacian137.ordinary_scaled_laplacian d hs K' hK' hK'O
  rw [Metric.tendstoUniformlyOn_iff] at hL
  obtain ⟨u, hu, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hL δ hδ)
  have hu0 : 0 < u := hu
  refine ⟨min η1 (min η2 (2 * u / 3)), lt_min hη1 (lt_min hη2 (by positivity)), ?_⟩
  intro q hq y hy hyη j
  have hy0 : y ≠ 0 := hy.ne'
  have hy1 : y < η1 := lt_of_lt_of_le hyη (min_le_left _ _)
  have hy2 : y < η2 := lt_of_lt_of_le hyη ((min_le_right _ _).trans (min_le_left _ _))
  have hy3 : y < 2 * u / 3 :=
    lt_of_lt_of_le hyη ((min_le_right _ _).trans (min_le_right _ _))
  have hp3 : extendPoint q y 3 = y := by simp [extendPoint]
  have hp3pos : 0 < extendPoint q y 3 := by rw [hp3]; exact hy
  have hρ : 0 < y / 2 := by positivity
  -- C² on the GT231 ball of radius `3ρ/2`, `ρ = y/2`
  have hC2 : ContDiffOn ℝ 2
      (fun z : KWTargetPerturbation.Point =>
        U d z - Real.log (z 3) - Real.log (boundaryModulus d q))
      {z | sdist2 (extendPoint q y) z < (3 * (y / 2) / 2) ^ 2} := by
    have h := Input2OrdinaryNormalLogCalculus137.frozen_log_contDiffOn d hs (extendPoint q y)
      hp3pos (Real.log (boundaryModulus d q))
    rwa [hp3] at h
  -- amplitude: `M0 = δ`
  have hM0 : ∀ z, sdist2 (extendPoint q y) z ≤ (y / 2) ^ 2 →
      |(fun z : KWTargetPerturbation.Point =>
        U d z - Real.log (z 3) - Real.log (boundaryModulus d q)) z| ≤ δ :=
    fun z hz => hamp q hq y hy hy2 z hz
  -- Laplacian: `M2 = 4δ/y²`
  have hM2 : ∀ z, sdist2 (extendPoint q y) z ≤ (y / 2) ^ 2 →
      |KWHGradGT313.lap (fun z : KWTargetPerturbation.Point =>
        U d z - Real.log (z 3) - Real.log (boundaryModulus d q)) z| ≤ 4 * δ / y ^ 2 := by
    intro z hz
    obtain ⟨hlo, hhi⟩ := Input2OrdinaryShrinkingCylinder137.height_bounds q y hy z hz
    have hz3 : 0 < z 3 := by linarith
    have hq'K := hfoot q hq y hy hy1 z hz
    have hlapz := (Input2OrdinaryNormalLogCalculus137.frozen_log_derivatives d hs z hz3
      (Real.log (boundaryModulus d q))).2
    have hz3u : z 3 ∈ Ioo (0 : ℝ) u := ⟨hz3, by linarith⟩
    have hlim : |z 3 ^ 2 * KWHGradGT313.lap (U d) z + 1| < δ := by
      have h' := hIoo hz3u _ hq'K
      rw [lap_U_footprint d hs q z hz3]
      rw [Real.dist_eq, zero_sub, abs_neg] at h'
      exact h'
    have hz3sq : 0 < z 3 ^ 2 := by positivity
    have key : KWHGradGT313.lap (fun z : KWTargetPerturbation.Point =>
        U d z - Real.log (z 3) - Real.log (boundaryModulus d q)) z =
        (z 3 ^ 2 * KWHGradGT313.lap (U d) z + 1) / z 3 ^ 2 := by
      rw [hlapz]
      field_simp
      ring
    have hyz : y ^ 2 ≤ 4 * z 3 ^ 2 := by nlinarith
    rw [key, abs_div, abs_of_pos hz3sq, div_le_div_iff₀ hz3sq (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hlim.le (sq_nonneg y),
      abs_nonneg (z 3 ^ 2 * KWHGradGT313.lap (U d) z + 1)]
  have hG := KWGT231Repair531.gt231 _ (extendPoint q y) (y / 2) δ (4 * δ / y ^ 2) hρ hC2 hM0
    hM2 j
  have hgrad := (Input2OrdinaryNormalLogCalculus137.frozen_log_derivatives d hs
    (extendPoint q y) hp3pos (Real.log (boundaryModulus d q))).1 j
  rw [hp3] at hgrad
  have e : y * KWStaticKWReconstruction.gradient (U d) j (extendPoint q y) -
      (if j = 2 then (1 : ℝ) else 0) =
      y * KWStaticKWReconstruction.gradient (fun z : KWTargetPerturbation.Point =>
        U d z - Real.log (z 3) - Real.log (boundaryModulus d q)) j (extendPoint q y) := by
    rw [hgrad]
    split_ifs <;> simp [mul_sub, hy0]
  rw [e, abs_mul, abs_of_pos hy]
  calc y * |KWStaticKWReconstruction.gradient (fun z : KWTargetPerturbation.Point =>
        U d z - Real.log (z 3) - Real.log (boundaryModulus d q)) j (extendPoint q y)|
      ≤ y * (3 / (y / 2) * δ + y / 2 / 2 * (4 * δ / y ^ 2)) :=
        mul_le_mul_of_nonneg_left hG hy.le
    _ = 7 * δ := by field_simp; ring

theorem ordinary_scaled_gradient
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ ordinaryBoundary d) (j : Fin 3) :
    TendstoUniformlyOn
      (fun (y : ℝ) (q : BoundaryPoint) =>
        y * KWStaticKWReconstruction.gradient (U d) j (extendPoint q y))
      (fun _ : BoundaryPoint => if j = 2 then (1 : ℝ) else 0)
      (𝓝[>] (0 : ℝ)) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨eta, heta, hbd⟩ := seven_delta d hs K hK hOrd (ε / 8) (by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds heta] with y hyη hy q hq
  rw [Real.dist_eq, abs_sub_comm]
  have h := hbd q hq y hy hyη j
  linarith

/-- T6: a wrong limit value fails at any point of `K` (limits along `𝓝[>] 0` are unique). -/
theorem wrong_limit_false
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ ordinaryBoundary d) (j : Fin 3) (q : BoundaryPoint) (hq : q ∈ K)
    (c : ℝ) (hc : c ≠ if j = 2 then (1 : ℝ) else 0) :
    ¬ TendstoUniformlyOn
      (fun (y : ℝ) (q : BoundaryPoint) =>
        y * KWStaticKWReconstruction.gradient (U d) j (extendPoint q y))
      (fun _ : BoundaryPoint => c) (𝓝[>] (0 : ℝ)) K := by
  intro hbad
  exact hc (tendsto_nhds_unique (hbad.tendsto_at hq)
    ((ordinary_scaled_gradient d hs K hK hOrd j).tendsto_at hq))

theorem wrong_j0_one (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K) (hOrd : K ⊆ ordinaryBoundary d)
    (q : BoundaryPoint) (hq : q ∈ K) :
    ¬ TendstoUniformlyOn
      (fun (y : ℝ) (q : BoundaryPoint) =>
        y * KWStaticKWReconstruction.gradient (U d) 0 (extendPoint q y))
      (fun _ : BoundaryPoint => (1 : ℝ)) (𝓝[>] (0 : ℝ)) K :=
  wrong_limit_false d hs K hK hOrd 0 q hq 1 (by simp)

theorem wrong_j1_one (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K) (hOrd : K ⊆ ordinaryBoundary d)
    (q : BoundaryPoint) (hq : q ∈ K) :
    ¬ TendstoUniformlyOn
      (fun (y : ℝ) (q : BoundaryPoint) =>
        y * KWStaticKWReconstruction.gradient (U d) 1 (extendPoint q y))
      (fun _ : BoundaryPoint => (1 : ℝ)) (𝓝[>] (0 : ℝ)) K :=
  wrong_limit_false d hs K hK hOrd 1 q hq 1 (by simp)

theorem wrong_j2_zero (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K) (hOrd : K ⊆ ordinaryBoundary d)
    (q : BoundaryPoint) (hq : q ∈ K) :
    ¬ TendstoUniformlyOn
      (fun (y : ℝ) (q : BoundaryPoint) =>
        y * KWStaticKWReconstruction.gradient (U d) 2 (extendPoint q y))
      (fun _ : BoundaryPoint => (0 : ℝ)) (𝓝[>] (0 : ℝ)) K :=
  wrong_limit_false d hs K hK hOrd 2 q hq 0 (by simp)

/-- Normal sign flip. -/
theorem wrong_j2_neg_one (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K) (hOrd : K ⊆ ordinaryBoundary d)
    (q : BoundaryPoint) (hq : q ∈ K) :
    ¬ TendstoUniformlyOn
      (fun (y : ℝ) (q : BoundaryPoint) =>
        y * KWStaticKWReconstruction.gradient (U d) 2 (extendPoint q y))
      (fun _ : BoundaryPoint => (-1 : ℝ)) (𝓝[>] (0 : ℝ)) K :=
  wrong_limit_false d hs K hK hOrd 2 q hq (-1) (by norm_num)

end Input2OrdinaryScaledGradient137

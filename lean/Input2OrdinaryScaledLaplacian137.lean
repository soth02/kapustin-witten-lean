import BGBGradBound256
import GInLap347
set_option autoImplicit false
open Filter Set
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget KWHGradGT313
open scoped Topology
namespace Input2OrdinaryScaledLaplacian137

/-! Job input2-ordlap-752-4cbcfc (planner unit input2/137/ORD-LAPLACE).
Route: S1 through the accepted bridge `KWHGradGIn347.lap_U_S1`, the planar potential at the
lifted point equals `boundaryModulus d q ^ 2` (`KWScalarCoordinateBridge.polynomial_potential`),
so at positive height `y^2 * lap U + 1 = 1 - exp (-2 k)` with `k = U - log (y B)`; S3 makes
`k` uniformly small on `K`, and `KWHGradGIn347.abs_one_sub_exp_le` transfers the limit. -/

/-- The planar potential at the lifted point `(q 1, q 2, y)` is the squared boundary modulus. -/
theorem potential_extendPoint (d : KWTargetApproximation.Data) (q : BoundaryPoint) (y : ℝ) :
    KWPolynomialKWReconstruction.potential (roots d)
        (KWScalarCoordinateBridge.spatialPoint (extendPoint q y)) =
      boundaryModulus d q ^ 2 := by
  have h := KWScalarCoordinateBridge.polynomial_potential (roots d) (extendPoint q 0)
  have hnn : 0 ≤ (Pr d (extendPoint q 0)) ^ 2 + (Pi d (extendPoint q 0)) ^ 2 := by positivity
  rw [boundaryModulus, Real.sq_sqrt hnn]
  simp only [Pr, Pi] at h ⊢
  rw [h]
  rfl

/-- T6 discriminator: the positive-height S1 rewrite of the normalized Laplacian. -/
theorem scaled_lap_eq (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (q : BoundaryPoint) (y : ℝ) (hy : 0 < y) (hB : 0 < boundaryModulus d q) :
    y ^ 2 * KWHGradGT313.lap (U d) (extendPoint q y) + 1 =
      1 - Real.exp (-2 * (U d (extendPoint q y) - Real.log (y * boundaryModulus d q))) := by
  have h3 : 0 < extendPoint q y 3 := by simpa [extendPoint] using hy
  rw [KWHGradGIn347.lap_U_S1 d hs (extendPoint q y) h3, potential_extendPoint]
  have hL : Real.exp (Real.log (y * boundaryModulus d q)) = y * boundaryModulus d q :=
    Real.exp_log (mul_pos hy hB)
  have e : -2 * (U d (extendPoint q y) - Real.log (y * boundaryModulus d q)) =
      -2 * U d (extendPoint q y) +
        (Real.log (y * boundaryModulus d q) + Real.log (y * boundaryModulus d q)) := by ring
  rw [e, Real.exp_add, Real.exp_add, hL]
  ring

theorem ordinary_scaled_laplacian
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ ordinaryBoundary d) :
    TendstoUniformlyOn
      (fun (y : ℝ) (q : BoundaryPoint) =>
        y ^ 2 * KWHGradGT313.lap (U d) (extendPoint q y) + 1)
      (fun _ : BoundaryPoint => (0 : ℝ)) (𝓝[>] (0 : ℝ)) K := by
  have hS3 := Metric.tendstoUniformlyOn_iff.1 (hs.2.2.2 K hK hOrd)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hC : (0 : ℝ) < 2 * Real.exp 1 := by positivity
  have hδ : (0 : ℝ) < min (1 / 2) (ε / (2 * Real.exp 1)) := lt_min (by norm_num) (div_pos hε hC)
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), 0 < y := self_mem_nhdsWithin
  filter_upwards [hS3 _ hδ, hpos] with y hk hy q hq
  have hB : 0 < boundaryModulus d q := hOrd hq
  have hkq := hk q hq
  rw [Real.dist_eq, zero_sub, abs_neg] at hkq
  rw [Real.dist_eq, zero_sub, abs_neg, scaled_lap_eq d hs q y hy hB]
  set k := U d (extendPoint q y) - Real.log (y * boundaryModulus d q)
  have hk1 : |k| < 1 / 2 := lt_of_lt_of_le hkq (min_le_left _ _)
  have hk2 : |k| * (2 * Real.exp 1) < ε :=
    (lt_div_iff₀ hC).1 (lt_of_lt_of_le hkq (min_le_right _ _))
  have he : Real.exp (2 * |k|) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  have hb := KWHGradGIn347.abs_one_sub_exp_le k
  have habs : 0 ≤ |k| := abs_nonneg k
  have h2 : 2 * |k| * Real.exp (2 * |k|) ≤ 2 * |k| * Real.exp 1 :=
    mul_le_mul_of_nonneg_left he (by positivity)
  linarith

end Input2OrdinaryScaledLaplacian137

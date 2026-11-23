import S3212

/-! Job 417: ScalarData clause check at explicit withScalar candidates.
S1 at withScalar u is the two-root PDE (S1_withScalar_iff). Every explicit
candidate tested fails exactly S1; no ScalarData witness is claimed. -/
set_option autoImplicit false
noncomputable section
namespace KWScalarData417
open KWTargetApproximation KWMinimumTarget KWDataExist212
open scoped Topology

/-- The potential of every withScalar datum: |z^2 - 16|^2 in coordinates. -/
theorem potential_withScalar (u : KWCoordinateLaplacian.Point → ℝ) (p : KWCoordinateLaplacian.Point) :
    KWPolynomialKWReconstruction.potential (roots (withScalar u)) p =
      ((p.1-4)^2+p.2.1^2)*((p.1+4)^2+p.2.1^2) := by
  simp [KWPolynomialKWReconstruction.potential, KWPhysicalJetGeometry.planarPotential,
    KWTargetApproximation.roots, withScalar, KWTargetAdmissibleDataFixture.data, Fin.prod_univ_two]

/-- S1 at a withScalar datum is exactly the two-root scalar PDE on y > 0. -/
theorem S1_withScalar_iff (u : KWCoordinateLaplacian.Point → ℝ) :
    S1 (withScalar u) ↔ ∀ p : KWCoordinateLaplacian.Point, 0 < p.2.2 →
      KWCoordinateLaplacian.laplacian u p +
        ((p.1-4)^2+p.2.1^2)*((p.1+4)^2+p.2.1^2) * Real.exp (-2*u p) = 0 := by
  unfold S1 KWCoordinateLaplacian.scalarResidual
  refine forall_congr' fun p => ?_
  rw [potential_withScalar]
  rfl

/-- ScalarData at a withScalar datum, clause by clause. -/
theorem scalarData_withScalar_iff (u : KWCoordinateLaplacian.Point → ℝ) :
    ScalarData (withScalar u) ↔ ScalarSmooth (withScalar u) ∧ S1 (withScalar u) ∧
      S2 (withScalar u) ∧ S3 (withScalar u) := Iff.rfl

/-- First-test candidate u = 0: the first failing clause is S1 (residual 256 at (0,0,1)). -/
theorem smooth_zero : ScalarSmooth (withScalar fun _ => 0) := contDiffOn_const

theorem not_S1_zero : ¬ S1 (withScalar fun _ => 0) := by
  rw [S1_withScalar_iff]
  intro h
  have h0 := h ((0:ℝ),(0:ℝ),(1:ℝ)) one_pos
  change deriv (deriv (fun _ : ℝ => (0:ℝ))) 0 + deriv (deriv (fun _ : ℝ => (0:ℝ))) 0 +
    deriv (deriv (fun _ : ℝ => (0:ℝ))) 1 +
      (((0:ℝ)-4)^2+(0:ℝ)^2)*(((0:ℝ)+4)^2+(0:ℝ)^2) * Real.exp (-2*0) = 0 at h0
  norm_num at h0

theorem not_scalarData_zero : ¬ ScalarData (withScalar fun _ => 0) := fun h => not_S1_zero h.2.1

/-- The accepted 212 smooth candidate d* = withScalar scal: ScalarData reduces to S1 alone,
and S1 fails there (212 not_S1). -/
theorem scalarData_dstar_iff_S1 : ScalarData dstar ↔ S1 dstar :=
  ⟨fun h => h.2.1, fun h => ⟨dstar_package.2.1, h, dstar_package.2.2.1, dstar_package.2.2.2.1⟩⟩

theorem not_scalarData_dstar : ¬ ScalarData dstar := fun h => not_S1 h.2.1

/-! C2 control: a concrete NON-smooth (discontinuous) scalar. Dropping the ScalarSmooth
clause does not admit it: S1 already fails at (0,0,2), residual 256*exp(-2). -/
noncomputable def stepScalar (z : KWCoordinateLaplacian.Point) : ℝ := if z.2.2 ≤ 1 then 0 else 1

theorem stepScalar_lap : KWCoordinateLaplacian.laplacian stepScalar ((0:ℝ),(0:ℝ),(2:ℝ)) = 0 := by
  have hx : KWCoordinateLaplacian.xSlice stepScalar ((0:ℝ),(0:ℝ),(2:ℝ)) = fun _ => (1:ℝ) := by
    funext t
    show (if (2:ℝ) ≤ 1 then (0:ℝ) else 1) = 1
    norm_num
  have hw : KWCoordinateLaplacian.wSlice stepScalar ((0:ℝ),(0:ℝ),(2:ℝ)) = fun _ => (1:ℝ) := by
    funext t
    show (if (2:ℝ) ≤ 1 then (0:ℝ) else 1) = 1
    norm_num
  have hy : KWCoordinateLaplacian.ySlice stepScalar ((0:ℝ),(0:ℝ),(2:ℝ)) =ᶠ[𝓝 (2:ℝ)]
      fun _ => (1:ℝ) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1:ℝ) < 2)] with t ht
    show (if t ≤ 1 then (0:ℝ) else 1) = 1
    rw [if_neg (not_le.2 ht)]
  unfold KWCoordinateLaplacian.laplacian
  rw [hx, hw]
  change _ + _ + deriv (deriv (KWCoordinateLaplacian.ySlice stepScalar ((0:ℝ),(0:ℝ),(2:ℝ)))) 2 = 0
  rw [hy.deriv.deriv_eq]
  simp

theorem not_S1_step : ¬ S1 (withScalar stepScalar) := by
  rw [S1_withScalar_iff]
  intro h
  have h0 := h ((0:ℝ),(0:ℝ),(2:ℝ)) two_pos
  rw [stepScalar_lap, zero_add] at h0
  have hpos : 0 < (((0:ℝ),(0:ℝ),(2:ℝ)).1-4)^2+(((0:ℝ),(0:ℝ),(2:ℝ)).2.1)^2 := by norm_num
  have hpos2 : 0 < (((0:ℝ),(0:ℝ),(2:ℝ)).1+4)^2+(((0:ℝ),(0:ℝ),(2:ℝ)).2.1)^2 := by norm_num
  have := mul_pos (mul_pos hpos hpos2) (Real.exp_pos (-2*stepScalar ((0:ℝ),(0:ℝ),(2:ℝ))))
  linarith

/-- Clause-drop mutant (ScalarSmooth dropped) is still false at the non-smooth step scalar. -/
theorem not_dropSmooth_step :
    ¬ (S1 (withScalar stepScalar) ∧ S2 (withScalar stepScalar) ∧ S3 (withScalar stepScalar)) :=
  fun h => not_S1_step h.1

end KWScalarData417

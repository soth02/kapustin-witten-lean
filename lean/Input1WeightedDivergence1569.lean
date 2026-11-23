import Input1ActualSmooth1565
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff BigOperators
namespace Input1WeightedDivergence1569
open RegularDistribution1545 TransposeTest1562 Input1ActualSmooth1565
noncomputable def density (z : E) : ℝ := (height z)⁻¹

theorem height_sq (z : E) (hz : z ∈ B) : height z ^ 2 = 1-z 0^2-z 1^2 :=
  Real.sq_sqrt (le_of_lt (disk_rad_positive z hz))

theorem coord_deriv (z : E) (i b : Fin 2) :
    fderiv ℝ (fun y : E => y i) z (basis b) = if i = b then 1 else 0 := by
  change fderiv ℝ (EuclideanSpace.proj i : E →L[ℝ] ℝ) z (basis b) = _
  rw [(EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.fderiv]
  simp [basis, EuclideanSpace.single_apply, eq_comm]

theorem height_deriv (z : E) (hz : z ∈ B) (b : Fin 2) :
    fderiv ℝ height z (basis b) = -z b / height z := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).hasFDerivAt (x := z)
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : E →L[ℝ] ℝ).hasFDerivAt (x := z)
  have hc : HasFDerivAt (fun _ : E => (1 : ℝ)) (0 : E →L[ℝ] ℝ) z := hasFDerivAt_const _ _
  have hr := (hc.sub (h0.mul h0)).sub (h1.mul h1)
  have hs := hr.sqrt (by simpa [pow_two] using ne_of_gt (disk_rad_positive z hz))
  have he : height = (fun y : E => Real.sqrt (1-y 0*y 0-y 1*y 1)) := by
    funext y; simp [height, pow_two]
  have hs' : HasFDerivAt (𝕜 := ℝ) height
      ((1/(2*height z)) • ((0 : E →L[ℝ] ℝ) -
        (z 0 • EuclideanSpace.proj 0 + z 0 • EuclideanSpace.proj 0) -
        (z 1 • EuclideanSpace.proj 1 + z 1 • EuclideanSpace.proj 1))) z := by
    rw [he]
    simpa [height, pow_two] using hs
  rw [hs'.fderiv]
  fin_cases b <;> simp [basis, EuclideanSpace.single_apply, height, pow_two] <;> ring

theorem height_diff (z : E) (hz : z ∈ B) : DifferentiableAt ℝ height z :=
  (height_smooth.contDiffAt (B_open.mem_nhds hz)).differentiableAt (by simp)

theorem density_diff (z : E) (hz : z ∈ B) : DifferentiableAt ℝ density z :=
  (height_diff z hz).inv (ne_of_gt (height_positive z hz))

theorem vertical_locally (z : E) (hz : z ∈ B) (b : Fin 2) :
    (fun y : E => density y * v y 2 b) =ᶠ[𝓝 z] (fun y => -y b) := by
  filter_upwards [B_open.mem_nhds hz] with y hy
  have hn := ne_of_gt (height_positive y hy)
  fin_cases b <;> dsimp [density, v] <;> field_simp [hn] <;> ring

theorem density_deriv (z : E) (hz : z ∈ B) (b : Fin 2) :
    fderiv ℝ density z (basis b) = z b / height z ^ 3 := by
  have hi := (hasDerivAt_inv (ne_of_gt (height_positive z hz))).comp_hasFDerivAt z
    (height_diff z hz).hasFDerivAt
  change fderiv ℝ ((fun y : ℝ => y⁻¹) ∘ height) z (basis b) = _
  rw [hi.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, height_deriv z hz b]
  field_simp
  <;> ring

theorem v_deriv (z : E) (hz : z ∈ B) (j : Fin 3) (b : Fin 2) :
    fderiv ℝ (fun y : E => v y j b) z (basis b) =
      ![![-2*z 0, -z 0], ![-z 1, -2*z 1],
        ![-(height z) + z 0^2 / height z, -(height z) + z 1^2 / height z]] j b := by
  have h0 : DifferentiableAt ℝ (fun y : E => y 0) z :=
    (disk_coordinate_smooth 0).differentiable (by simp) z
  have h1 : DifferentiableAt ℝ (fun y : E => y 1) z :=
    (disk_coordinate_smooth 1).differentiable (by simp) z
  have hh := height_diff z hz
  fin_cases j <;> fin_cases b
  all_goals
    simp [v, pow_two, fderiv_sub (differentiableAt_const (1 : ℝ)) (h0.mul h0),
      fderiv_sub (differentiableAt_const (1 : ℝ)) (h1.mul h1), fderiv_mul h0 h0,
      fderiv_mul h1 h1, fderiv_mul h0 h1, fderiv_mul h0.neg h1, fderiv_mul hh.neg h0,
      fderiv_mul hh.neg h1, fderiv_mul hh h0, fderiv_mul hh h1, fderiv_neg, fderiv_const,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.zero_apply, smul_eq_mul, coord_deriv,
      height_deriv z hz]
  all_goals ring

theorem weighted_divergence (z : E) (hz : z ∈ B) (j : Fin 3) :
    (∑ b : Fin 2, fderiv ℝ (fun y : E => density y * v y j b) z (basis b)) =
      -2 * graphVec z j * density z := by
  have hd := density_diff z hz
  have hv (b : Fin 2) : DifferentiableAt ℝ (fun y => v y j b) z :=
    ((v_smooth j b).contDiffAt (B_open.mem_nhds hz)).differentiableAt (by simp)
  have hn := ne_of_gt (height_positive z hz)
  have hsq := height_sq z hz
  simp only [Fin.sum_univ_two, fderiv_mul hd (hv _),
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    v_deriv z hz, density_deriv z hz]
  fin_cases j
  all_goals
    simp [graphVec, coordVec, density, v]
  all_goals
    field_simp [hn]
  · linear_combination -(z 0 * height z ^ 2) * hsq
  · linear_combination -(z 1 * height z ^ 2) * hsq
  · ring
end Input1WeightedDivergence1569

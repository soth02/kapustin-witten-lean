import Input1ActualSmooth1565
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped ContDiff BigOperators
namespace Input1ChartLaplacian1570
open RegularDistribution1545 TransposeTest1562 Input1ActualSmooth1565
noncomputable def V (z : E) (j : Fin 3) : E :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (v z j)
noncomputable def D (b : Fin 2) (F : E → ℝ) (z : E) : ℝ :=
  fderiv ℝ F z (basis b)
noncomputable def D2 (b c : Fin 2) (F : E → ℝ) (z : E) : ℝ :=
  fderiv ℝ (fun y => D c F y) z (basis b)

theorem height_sq (z : E) (hz : z ∈ B) : height z ^ 2 = 1-z 0^2-z 1^2 :=
  Real.sq_sqrt (le_of_lt (disk_rad_positive z hz))

theorem vector_split (u : E) : u = u 0 • basis 0 + u 1 • basis 1 := by
  ext i
  fin_cases i <;> simp [basis, EuclideanSpace.single_apply]

theorem linear_split (L : E →L[ℝ] ℝ) (u : E) :
    L u = u 0 * L (basis 0) + u 1 * L (basis 1) := by
  conv_lhs => rw [vector_split u]
  simp

theorem V_apply (z : E) (j : Fin 3) (b : Fin 2) : V z j b = v z j b := rfl

theorem gram (z : E) (hz : z ∈ B) (b c : Fin 2) :
    (∑ j : Fin 3, v z j b * v z j c) =
      (if b = c then 1 else 0) - z b * z c := by
  have hs := height_sq z hz
  fin_cases b <;> fin_cases c <;>
    simp [Fin.sum_univ_three, v]
  all_goals first | linear_combination (z 0*z 0)*hs |
    linear_combination (z 0*z 1)*hs | linear_combination (z 1*z 0)*hs |
    linear_combination (z 1*z 1)*hs

theorem hessian_contract (z : E) (hz : z ∈ B) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : H (basis 1) (basis 0) = H (basis 0) (basis 1)) :
    (∑ j : Fin 3, H (V z j) (V z j)) =
      (1-z 0^2)*H (basis 0) (basis 0) -
      (2*z 0*z 1)*H (basis 0) (basis 1) +
      (1-z 1^2)*H (basis 1) (basis 1) := by
  have he (u : E) : H u u = u 0*u 0*H (basis 0) (basis 0) +
      u 0*u 1*H (basis 0) (basis 1) + u 1*u 0*H (basis 1) (basis 0) +
      u 1*u 1*H (basis 1) (basis 1) := by
    conv_lhs => rw [vector_split u]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  conv_lhs => arg 2; ext j; rw [he]
  simp_rw [V_apply]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [gram z hz 0 0, gram z hz 0 1, gram z hz 1 0, gram z hz 1 1, hs]
  simp only [ite_true, ite_false, Fin.isValue, Fin.reduceEq]
  ring
theorem coord_deriv (z u : E) (b : Fin 2) :
    fderiv ℝ (fun y : E => y b) z u = u b := by
  exact congrArg (fun L : E →L[ℝ] ℝ => L u) (EuclideanSpace.proj b).hasFDerivAt.fderiv

theorem height_deriv (z : E) (hz : z ∈ B) (u : E) :
    height z * fderiv ℝ height z u = -z 0*u 0-z 1*u 1 := by
  have hh := (height_smooth.contDiffAt (B_open.mem_nhds hz)).differentiableAt (by simp)
  have hc (b : Fin 2) : DifferentiableAt ℝ (fun y : E => y b) z := (EuclideanSpace.proj b : E →L[ℝ] ℝ).differentiableAt
  have he : (fun y : E => height y * height y) =ᶠ[nhds z]
      (fun y => 1 - y 0*y 0-y 1*y 1) := by
    filter_upwards [B_open.mem_nhds hz] with y hy
    nlinarith [height_sq y hy]
  have hd := congrArg (fun L : E →L[ℝ] ℝ => L u) he.fderiv_eq
  rw [fderiv_mul hh hh,
    fderiv_sub ((differentiableAt_const _).sub ((hc 0).mul (hc 0))) ((hc 1).mul (hc 1)),
    fderiv_sub (differentiableAt_const _) ((hc 0).mul (hc 0)),
    fderiv_mul (hc 0) (hc 0), fderiv_mul (hc 1) (hc 1)] at hd
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, fderiv_const, ContinuousLinearMap.zero_apply,
    smul_eq_mul, coord_deriv] at hd
  simp at hd
  linarith

theorem V_function (j : Fin 3) : (fun y => V y j) =
    (fun y => v y j 0 • basis 0 + v y j 1 • basis 1) := by
  funext y
  simpa only [V_apply] using vector_split (V y j)

theorem V_diff (z : E) (hz : z ∈ B) (j : Fin 3) :
    DifferentiableAt ℝ (fun y => V y j) z := by
  rw [V_function]
  exact (((v_smooth j 0).contDiffAt (B_open.mem_nhds hz)).differentiableAt (by simp)).smul
    (differentiableAt_const _) |>.add
    ((((v_smooth j 1).contDiffAt (B_open.mem_nhds hz)).differentiableAt (by simp)).smul
    (differentiableAt_const _))

theorem D2_eq (F : E → ℝ) (z : E) (hF : ContDiffAt ℝ 2 F z) (b c : Fin 2) :
    D2 b c F z = fderiv ℝ (fderiv ℝ F) z (basis b) (basis c) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold D2 D
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem v_deriv (z : E) (hz : z ∈ B) (u : E) (j : Fin 3) (b : Fin 2) :
    fderiv ℝ (fun y => v y j b) z u =
      ![![-2*z 0*u 0, -u 0*z 1-z 0*u 1],
        ![-u 0*z 1-z 0*u 1, -2*z 1*u 1],
        ![-(fderiv ℝ height z u)*z 0-height z*u 0,
          -(fderiv ℝ height z u)*z 1-height z*u 1]] j b := by
  have hh := (height_smooth.contDiffAt (B_open.mem_nhds hz)).differentiableAt (by simp)
  have hc (b : Fin 2) : DifferentiableAt ℝ (fun y : E => y b) z := (EuclideanSpace.proj b : E →L[ℝ] ℝ).differentiableAt
  fin_cases j <;> fin_cases b
  all_goals first
    | change fderiv ℝ (fun y : E => 1-y 0^2) z u = -2*z 0*u 0
    | change fderiv ℝ (fun y : E => 1-y 1^2) z u = -2*z 1*u 1
    | change fderiv ℝ (fun y : E => -y 0*y 1) z u = -u 0*z 1-z 0*u 1
    | change fderiv ℝ (fun y : E => -height y*y 0) z u =
        -(fderiv ℝ height z u)*z 0-height z*u 0
    | change fderiv ℝ (fun y : E => -height y*y 1) z u =
        -(fderiv ℝ height z u)*z 1-height z*u 1
  all_goals try simp only [pow_two]
  all_goals try simp only [fderiv_sub (differentiableAt_const _) ((hc 0).mul (hc 0)),
    fderiv_sub (differentiableAt_const _) ((hc 1).mul (hc 1)),
    fderiv_mul (hc 0) (hc 0), fderiv_mul (hc 1) (hc 1),
    fderiv_mul (hc 0).neg (hc 1), fderiv_mul hh.neg (hc 0),
    fderiv_mul hh.neg (hc 1), fderiv_neg, fderiv_const,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.zero_apply, smul_eq_mul, coord_deriv]
  all_goals simp
  all_goals ring

theorem drift_scalar (z : E) (hz : z ∈ B) (b : Fin 2) :
    (∑ j : Fin 3, fderiv ℝ (fun y => v y j b) z (V z j)) = -2*z b := by
  simp_rw [v_deriv z hz]
  have hd := height_deriv z hz (V z 2)
  have hs := height_sq z hz
  simp [V_apply, v] at hd
  have hdh : fderiv ℝ height z (V z 2) = z 0^2+z 1^2 := by
    apply (mul_left_cancel₀ (ne_of_gt (height_positive z hz)))
    nlinarith [hd]
  fin_cases b <;> simp [Fin.sum_univ_three, V_apply, v, hdh]
  · linear_combination (z 0)*hs
  · linear_combination (z 1)*hs

theorem V_deriv (z : E) (hz : z ∈ B) (u : E) (j : Fin 3) :
    fderiv ℝ (fun y => V y j) z u =
      fderiv ℝ (fun y => v y j 0) z u • basis 0 +
      fderiv ℝ (fun y => v y j 1) z u • basis 1 := by
  have hc (b : Fin 2) : DifferentiableAt ℝ (fun y => v y j b) z :=
    ((v_smooth j b).contDiffAt (B_open.mem_nhds hz)).differentiableAt (by simp)
  rw [V_function, fderiv_add ((hc 0).smul_const _) ((hc 1).smul_const _),
    fderiv_smul_const (hc 0), fderiv_smul_const (hc 1)]
  rfl

theorem chart_tangent_square (F : E → ℝ) (hF : ContDiffOn ℝ 2 F B)
    (z : E) (hz : z ∈ B) :
    (∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ F y (V y j)) z (V z j)) =
      (1-z 0^2)*D2 0 0 F z - (2*z 0*z 1)*D2 0 1 F z +
      (1-z 1^2)*D2 1 1 F z - (2*z 0)*D 0 F z - (2*z 1)*D 1 F z := by
  have hf := hF.contDiffAt (B_open.mem_nhds hz)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (j : Fin 3) :
      fderiv ℝ (fun y => fderiv ℝ F y (V y j)) z (V z j) =
      fderiv ℝ F z (fderiv ℝ (fun y => V y j) z (V z j)) +
      fderiv ℝ (fderiv ℝ F) z (V z j) (V z j) := by
    rw [fderiv_clm_apply hd (V_diff z hz j)]
    rfl
  have ht : (∑ j : Fin 3, fderiv ℝ F z (fderiv ℝ (fun y => V y j) z (V z j))) =
      (-2*z 0)*D 0 F z + (-2*z 1)*D 1 F z := by
    simp_rw [V_deriv z hz, map_add, map_smul, smul_eq_mul]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [drift_scalar z hz 0, drift_scalar z hz 1]
    rfl
  simp_rw [he]
  rw [Finset.sum_add_distrib, ht, hessian_contract z hz _
    ((hf.isSymmSndFDerivAt (by norm_num)) (basis 1) (basis 0))]
  rw [D2_eq F z hf 0 0, D2_eq F z hf 0 1, D2_eq F z hf 1 1]
  ring

end Input1ChartLaplacian1570


import ScalarNormalizedGeometry
import A3ScalarRescaledJets

noncomputable section
namespace KWScalarNormalizedPotential
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWA3ScalarRescaleDefs KWScalarNormalizedGeometry
open KWA3ScalarForcingHolder (scalarBall)
open scoped ContDiff

def rootFactor (d : Data) (p : Point) (j : Fin 2) (z : Spatial) : ℝ :=
  ((p 1-center d j+p 3*z 0)^2+(p 2+p 3*z 1)^2)/(distance d j p)^2

def normalizedPotential (d : Data) (p : Point) (z : Spatial) : ℝ :=
  -(rootFactor d p 0 z * rootFactor d p 1 z)

theorem rootFactor_smooth (d : Data) (p : Point) (j : Fin 2) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (rootFactor d p j) := by
  unfold rootFactor
  simp only [div_eq_mul_inv]
  exact ((((contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ 0))).pow 2).add
    ((contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ 1))).pow 2)).mul
      contDiff_const)

theorem normalizedPotential_smooth (d : Data) (p : Point) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (normalizedPotential d p) :=
  ((rootFactor_smooth d p 0).mul (rootFactor_smooth d p 1)).neg

theorem rootFactor_bounds (d : Data) (p : Point) (hp : p ∈ halfSpace)
    (j : Fin 2) (z : Spatial) (hz : z ∈ scalarBall) :
    0 ≤ rootFactor d p j z ∧ rootFactor d p j z ≤ 4 := by
  have hy : 0 < p 3 := hp
  have hr : 0 < distance d j p := Real.sqrt_pos.2 (by positivity)
  have hb := (distance_comparison d p z hz j).2
  have hq : 0 ≤ distance d j (transversePoint p (p 3) z) := Real.sqrt_nonneg _
  have hq2 : (distance d j (transversePoint p (p 3) z))^2 =
      (p 1-center d j+p 3*z 0)^2+(p 2+p 3*z 1)^2+(p 3+p 3*z 2)^2 := by
    change (Real.sqrt ((p 1+p 3*z 0-center d j)^2+
      (p 2+p 3*z 1)^2+(p 3+p 3*z 2)^2))^2 = _
    rw [Real.sq_sqrt (by positivity)]
    ring
  unfold rootFactor
  refine ⟨by positivity, (div_le_iff₀ (sq_pos_of_pos hr)).mpr ?_⟩
  nlinarith [sq_nonneg (p 3+p 3*z 2)]

theorem rootFactor_derivative (d : Data) (p : Point) (j : Fin 2)
    (z : Spatial) (i : Fin 3) :
    spatialDeriv (rootFactor d p j) z i =
      ![2*p 3*(p 1-center d j+p 3*z 0)/(distance d j p)^2,
        2*p 3*(p 2+p 3*z 1)/(distance d j p)^2,0] i := by
  unfold spatialDeriv
  fin_cases i
  · have he := ((((hasDerivAt_id (z 0)).const_mul (p 3)).const_add
      (p 1-center d j)).pow 2).add_const ((p 2+p 3*z 1)^2)
    convert (he.div_const ((distance d j p)^2)).deriv using 1
    all_goals simp [rootFactor,Function.update]
    all_goals ring
  · have he := ((((hasDerivAt_id (z 1)).const_mul (p 3)).const_add
      (p 2)).pow 2).const_add ((p 1-center d j+p 3*z 0)^2)
    convert (he.div_const ((distance d j p)^2)).deriv using 1
    all_goals simp [rootFactor,Function.update]
    all_goals ring
  · have he := hasDerivAt_const (z 2) (rootFactor d p j z)
    convert he.deriv using 1

theorem rootFactor_derivative_bound (d : Data) (p : Point) (hp : p ∈ halfSpace)
    (j : Fin 2) (z : Spatial) (hz : z ∈ scalarBall) (i : Fin 3) :
    |spatialDeriv (rootFactor d p j) z i| ≤ 4 := by
  have hy : 0 < p 3 := hp
  have hr : 0 < distance d j p := Real.sqrt_pos.2 (by positivity)
  have hr2 : (distance d j p)^2 = (p 1-center d j)^2+(p 2)^2+(p 3)^2 :=
    Real.sq_sqrt (by positivity)
  have hhy : p 3 ≤ distance d j p := by
    nlinarith [sq_nonneg (p 1-center d j),sq_nonneg (p 2)]
  have hb := (rootFactor_bounds d p hp j z hz).2
  unfold rootFactor at hb
  have hs := (div_le_iff₀ (sq_pos_of_pos hr)).mp hb
  have hx : |p 1-center d j+p 3*z 0| ≤ 2*distance d j p := by
    nlinarith [sq_abs (p 1-center d j+p 3*z 0),
      abs_nonneg (p 1-center d j+p 3*z 0),sq_nonneg (p 2+p 3*z 1)]
  have hw : |p 2+p 3*z 1| ≤ 2*distance d j p := by
    nlinarith [sq_abs (p 2+p 3*z 1),
      abs_nonneg (p 2+p 3*z 1),sq_nonneg (p 1-center d j+p 3*z 0)]
  rw [rootFactor_derivative]
  fin_cases i
  · change |2*p 3*(p 1-center d j+p 3*z 0)/(distance d j p)^2| ≤ 4
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (show 0<(2:ℝ) by norm_num),
      abs_of_pos hy,abs_of_nonneg (sq_nonneg (distance d j p))]
    apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    nlinarith [mul_le_mul hhy hx (abs_nonneg _) hr.le]
  · change |2*p 3*(p 2+p 3*z 1)/(distance d j p)^2| ≤ 4
    rw [abs_div,abs_mul,abs_mul,
      abs_of_pos (show 0<(2:ℝ) by norm_num),abs_of_pos hy,abs_of_nonneg (sq_nonneg (distance d j p))]
    apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    nlinarith [mul_le_mul hhy hw (abs_nonneg _) hr.le]
  · norm_num

theorem normalizedPotential_bounds (d : Data) (p : Point) (hp : p ∈ halfSpace)
    (z : Spatial) (hz : z ∈ scalarBall) :
    |normalizedPotential d p z| ≤ 16 := by
  obtain ⟨ha,hb⟩ := rootFactor_bounds d p hp 0 z hz
  obtain ⟨hc,he⟩ := rootFactor_bounds d p hp 1 z hz
  rw [normalizedPotential,abs_neg,abs_mul,abs_of_nonneg ha,abs_of_nonneg hc]
  nlinarith [mul_le_mul hb he hc (by norm_num : 0 ≤ (4:ℝ))]

theorem rootFactor_slice_differentiable (d : Data) (p : Point) (j : Fin 2)
    (z : Spatial) (i : Fin 3) :
    DifferentiableAt ℝ (fun t => rootFactor d p j (Function.update z i t)) (z i) := by
  have hf := (rootFactor_smooth d p j).differentiable (by simp)
  exact (hf _).comp _ (hasDerivAt_update z i (z i)).differentiableAt

theorem normalizedPotential_derivative (d : Data) (p : Point)
    (z : Spatial) (i : Fin 3) :
    spatialDeriv (normalizedPotential d p) z i =
      -(spatialDeriv (rootFactor d p 0) z i * rootFactor d p 1 z +
        rootFactor d p 0 z * spatialDeriv (rootFactor d p 1) z i) := by
  unfold spatialDeriv normalizedPotential
  rw [deriv.neg,deriv_mul (rootFactor_slice_differentiable d p 0 z i)
    (rootFactor_slice_differentiable d p 1 z i)]
  simp

theorem normalizedPotential_derivative_bound (d : Data) (p : Point) (hp : p ∈ halfSpace)
    (z : Spatial) (hz : z ∈ scalarBall) (i : Fin 3) :
    |spatialDeriv (normalizedPotential d p) z i| ≤ 32 := by
  obtain ⟨ha,hb⟩ := rootFactor_bounds d p hp 0 z hz
  obtain ⟨hc,he⟩ := rootFactor_bounds d p hp 1 z hz
  have hd := rootFactor_derivative_bound d p hp 0 z hz i
  have hf := rootFactor_derivative_bound d p hp 1 z hz i
  rw [normalizedPotential_derivative,abs_neg]
  calc
    _ ≤ |spatialDeriv (rootFactor d p 0) z i * rootFactor d p 1 z| +
        |rootFactor d p 0 z * spatialDeriv (rootFactor d p 1) z i| := abs_add _ _
    _ ≤ 32 := by
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hc]
      nlinarith [mul_le_mul hd he hc (by norm_num : 0 ≤ (4:ℝ)),
        mul_le_mul hb hf (abs_nonneg _) (by norm_num : 0 ≤ (4:ℝ))]

end KWScalarNormalizedPotential
